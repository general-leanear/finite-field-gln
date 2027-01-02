#!/usr/bin/env python3
"""Prepare and publish the checked Linux Lake caches for the tagged release."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'x86_64-unknown-linux-gnu'


def run(*args: str, capture: bool = False) -> str:
    result = subprocess.run(args, cwd=ROOT, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout.strip() if capture else ''


def digest(path: Path) -> str:
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def package_builds() -> list[tuple[str, Path]]:
    config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    result = [(config['name'], ROOT)]
    for requirement in config.get('require', []):
        if 'path' not in requirement:
            continue
        path = (ROOT / requirement['path']).resolve()
        if not path.is_relative_to(ROOT):
            raise ValueError('Release caches require vendored dependencies inside the repository')
        result.append((requirement['name'], path))
    return result


def checked_release_tag() -> str:
    commit = run('git', 'rev-parse', 'HEAD', capture=True)
    if run('git', 'status', '--porcelain', '--untracked-files=normal', capture=True):
        raise ValueError('Release caches require a clean source tree')
    if (ROOT / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.37.1':
        raise ValueError('The release tag requires the Lean 4.37.1 toolchain')
    expected = os.environ.get('GITHUB_SHA', commit)
    if commit != expected:
        raise ValueError('The checked-out commit differs from the workflow commit')
    tagged = subprocess.run(
        ['git', 'rev-parse', '--verify', 'refs/tags/vinit-lean-4.37.1^{commit}'], cwd=ROOT,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if tagged.returncode or tagged.stdout.strip() != commit:
        raise ValueError('The vinit-lean-4.37.1 tag must identify the checked-out commit')
    return 'vinit-lean-4.37.1'


def workflow_mode() -> tuple[bool, bool]:
    """Build a planned release once on its tag; check ordinary branch updates."""
    ref = os.environ.get('GITHUB_REF')
    if ref == 'refs/tags/vinit-lean-4.37.1':
        checked_release_tag()
        return True, True
    if os.environ.get('GITHUB_EVENT_NAME') == 'push' and ref == 'refs/heads/main':
        tagged = subprocess.run(
            ['git', 'rev-parse', '--verify', 'refs/tags/vinit-lean-4.37.1^{commit}'], cwd=ROOT,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        if not tagged.returncode and tagged.stdout.strip() == run(
                'git', 'rev-parse', 'HEAD', capture=True):
            return False, False
        message = run('git', 'log', '-1', '--format=%B', capture=True)
        if 'Release-Tag: vinit-lean-4.37.1' in message.splitlines():
            return False, False
        # Register the workflow on main before pushing the release tag separately.
        # Only the two-commit initial publication skips the untagged main build.
        if (run('git', 'log', '-1', '--format=%s', capture=True) == 'init'
                and run('git', 'rev-list', '--count', 'HEAD', capture=True) == '2'):
            return False, False
    return True, False


def library_modules() -> list[str]:
    """List every module selected by this project's explicit library globs."""
    config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    modules = set()
    for library in config['lean_lib']:
        for pattern in library.get('globs', [library['name'], library['name'] + '.+']):
            if pattern.endswith('.+'):
                directory = ROOT.joinpath(*pattern[:-2].split('.'))
                if not directory.is_dir():
                    raise ValueError(f'Missing library directory: {pattern}')
                modules.update('.'.join(path.relative_to(ROOT).with_suffix('').parts)
                               for path in directory.rglob('*.lean'))
            elif '*' in pattern or '+' in pattern:
                raise ValueError(f'Unsupported release library glob: {pattern}')
            else:
                path = ROOT.joinpath(*pattern.split('.')).with_suffix('.lean')
                if not path.is_file():
                    raise ValueError(f'Missing library module: {pattern}')
                modules.add(pattern)
    if not modules:
        raise ValueError('The release must contain library modules')
    return sorted(modules)


def prepare() -> None:
    tag = checked_release_tag()
    compiler = run('lake', 'env', 'lean', '--version', capture=True)
    if platform.system() != 'Linux' or TARGET not in compiler:
        raise ValueError('Tagged public caches target Linux x86-64')
    output = ROOT / '.lake' / 'release-cache'
    output.mkdir(parents=True, exist_ok=True)
    builds = package_builds()
    modules = library_modules()
    archives = []
    for name, path in builds:
        build = path / '.lake' / 'build'
        if not (build / 'lib' / 'lean').is_dir():
            raise ValueError(f'Missing compiled library for {name}; run scripts/check.sh first')
        archive = output / f'{name}-{TARGET}.tar.gz'
        if path == ROOT:
            run('lake', 'pack', str(archive))
        else:
            run('tar', '-czf', str(archive), '-C', str(build), '.')
        archives.append(archive)

    # Test the archives with all original project and vendor outputs set aside.
    # Keep dependency outputs, and use --no-build to reject any source rebuild.
    with tempfile.TemporaryDirectory(prefix='release-restore-', dir=ROOT / '.lake') as temporary:
        backups = []
        try:
            for (name, path), archive in zip(builds, archives, strict=True):
                build = path / '.lake' / 'build'
                backup = Path(temporary) / name
                shutil.move(build, backup)
                backups.append((build, backup))
                if path == ROOT:
                    run('lake', 'unpack', str(archive))
                else:
                    build.mkdir(parents=True)
                    run('tar', '-xzf', str(archive), '-C', str(build))
            for module in modules:
                artifact = ROOT / '.lake/build/lib/lean' / Path(*module.split('.')).with_suffix('.olean')
                if not artifact.is_file():
                    raise ValueError(f'Restored archive is missing module: {module}')
            run('lake', '--no-build', 'build', *modules)
            with tempfile.TemporaryDirectory(prefix='release-import-') as imports:
                driver = Path(imports) / 'Main.lean'
                driver.write_text(''.join(f'import {module}\n' for module in modules))
                run('lake', 'env', 'lean', str(driver))
        finally:
            for build, backup in reversed(backups):
                if build.exists():
                    shutil.rmtree(build)
                shutil.move(backup, build)

    manifest = ROOT / 'lake-manifest.json'
    metadata = {
        'schema': 1,
        'commit': run('git', 'rev-parse', 'HEAD', capture=True),
        'tree': run('git', 'rev-parse', 'HEAD^{tree}', capture=True),
        'tag': tag,
        'package': builds[0][0],
        'toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'compiler': compiler,
        'target': TARGET,
        'manifest_sha256': digest(manifest),
        'dependencies': json.loads(manifest.read_text())['packages'],
        'archives': {archive.name: digest(archive) for archive in archives},
        'modules': modules,
        'restore_check': 'lake --no-build build (all library modules); lake env lean (all library imports)',
    }
    metadata_file = output / 'build-metadata.json'
    metadata_file.write_text(json.dumps(metadata, indent=2) + '\n')
    files = archives + [metadata_file]
    (output / 'SHA256SUMS').write_text(''.join(
        f'{digest(path)}  {path.name}\n' for path in files))
    print(f'Prepared and restored {len(archives)} checked Lake archive(s) for {tag}.')


def release_commit(refs: str, tag: str) -> str | None:
    parsed = dict(reversed(line.split(maxsplit=1)) for line in refs.splitlines() if line.strip())
    return parsed.get(f'refs/tags/{tag}^{{}}', parsed.get(f'refs/tags/{tag}'))


def publish() -> None:
    tag = checked_release_tag()
    if os.environ.get('GITHUB_REF') != 'refs/tags/vinit-lean-4.37.1':
        raise ValueError('Tagged caches may only be published from the vinit-lean-4.37.1 tag')
    commit = run('git', 'rev-parse', 'HEAD', capture=True)
    output = ROOT / '.lake' / 'release-cache'
    metadata_file = output / 'build-metadata.json'
    metadata = json.loads(metadata_file.read_text())
    if metadata['commit'] != commit or metadata['tag'] != tag:
        raise ValueError('Prepared caches belong to a different commit or release')
    if metadata['manifest_sha256'] != digest(ROOT / 'lake-manifest.json'):
        raise ValueError('Dependency manifest changed after preparing caches')
    for name, checksum in metadata['archives'].items():
        if Path(name).name != name or digest(output / name) != checksum:
            raise ValueError(f'Archive checksum mismatch: {name}')
    refs = run('git', 'ls-remote', '--tags', 'origin', f'refs/tags/{tag}',
               f'refs/tags/{tag}^{{}}', capture=True)
    existing = release_commit(refs, tag)
    if existing is not None and existing != commit:
        raise ValueError(f'{tag} already identifies another commit; refusing to replace it')
    repository = os.environ['GITHUB_REPOSITORY']
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', repository):
        raise ValueError('Invalid GitHub repository name')
    exists = subprocess.run(['gh', 'release', 'view', tag, '--repo', repository],
                            cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if exists.returncode != 0:
        notes = output / 'release-notes.md'
        notes.write_text(
            f'Tagged {metadata["package"]} release at `{commit}`.\n\n'
            f'Lake build caches target `{TARGET}` with `{metadata["toolchain"]}`. '
            'The source checks, full build, declaration audit and documentation '
            'examples passed before packaging. Archive restoration passed with '
            '`lake --no-build build` and a full-library import.\n\n'
            'Checksums and exact dependency revisions are included in '
            '`SHA256SUMS` and `build-metadata.json`.\n')
        run('gh', 'release', 'create', tag, '--repo', repository,
            '--target', commit, '--title', tag, '--notes-file', str(notes))
    files = [output / name for name in metadata['archives']]
    files += [metadata_file, output / 'SHA256SUMS']
    run('gh', 'release', 'upload', tag, '--repo', repository, '--clobber',
        *(str(path) for path in files))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['route', 'check', 'prepare', 'publish'])
    args = parser.parse_args()
    if args.action == 'route':
        check, publish_cache = workflow_mode()
        output = f'run-check={str(check).lower()}\npublish={str(publish_cache).lower()}\n'
        with open(os.environ['GITHUB_OUTPUT'], 'a') as destination:
            destination.write(output)
        print(output, end='')
    elif args.action == 'check':
        print('Checked tagged release:', checked_release_tag())
    elif args.action == 'prepare':
        prepare()
    else:
        publish()


if __name__ == '__main__':
    main()
