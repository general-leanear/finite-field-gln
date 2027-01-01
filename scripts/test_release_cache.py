"""Release guards must preserve the GitHub init and reject conflicting tags."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import release_cache


class ReleaseGuards(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='release-guards-')
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.git('init', '--quiet', '--initial-branch=main')
        self.git('config', 'user.name', 'Release test')
        self.git('config', 'user.email', 'release-test@example.invalid')
        (self.root / '.gitignore').write_text('.lake/\n')
        (self.root / 'lakefile.toml').write_text('name = "Example"\nversion = "0.1.0"\n')
        (self.root / 'lake-manifest.json').write_text('{"packages": []}\n')
        self.git('add', '.')
        self.git('commit', '--quiet', '-m', 'Initial commit')
        (self.root / 'Example.lean').write_text('def value := 1\n')
        self.git('add', '.')
        self.git('commit', '--quiet', '-m', 'init')
        self.commit = self.git('rev-parse', 'HEAD')
        self.addCleanup(patch.stopall)
        patch.object(release_cache, 'ROOT', self.root).start()
        patch.dict(os.environ, {'GITHUB_SHA': self.commit, 'GITHUB_REF': 'refs/heads/main',
                                'GITHUB_REPOSITORY': 'example/project'}).start()

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), *args], text=True).strip()

    def test_accepts_source_init_above_github_init(self):
        self.assertEqual(release_cache.checked_release_tag(), 'v0.1.0')

    def test_rejects_uncommitted_sources(self):
        (self.root / 'Example.lean').write_text('def value := 2\n')
        with self.assertRaisesRegex(ValueError, 'clean source tree'):
            release_cache.checked_release_tag()

    def test_rejects_additional_history(self):
        self.git('commit', '--quiet', '--allow-empty', '-m', 'Later change')
        with self.assertRaisesRegex(ValueError, 'GitHub init'):
            release_cache.checked_release_tag()

    def test_rejects_wrong_workflow_commit(self):
        with patch.dict(os.environ, {'GITHUB_SHA': 'a' * 40}):
            with self.assertRaisesRegex(ValueError, 'workflow commit'):
                release_cache.checked_release_tag()

    def test_resolves_annotated_and_lightweight_release_tags(self):
        lightweight = f'{self.commit}\trefs/tags/v0.1.0\n'
        self.assertEqual(release_cache.release_commit(lightweight, 'v0.1.0'), self.commit)
        annotated = f'{"a" * 40}\trefs/tags/v0.1.0\n{self.commit}\trefs/tags/v0.1.0^{{}}\n'
        self.assertEqual(release_cache.release_commit(annotated, 'v0.1.0'), self.commit)
        self.assertIsNone(release_cache.release_commit('', 'v0.1.0'))

    def test_rejects_conflicting_remote_tag_before_publishing(self):
        output = self.root / '.lake/release-cache'
        output.mkdir(parents=True)
        archive = output / 'Example.tar.gz'
        archive.write_bytes(b'checked archive fixture')
        metadata = {'commit': self.commit, 'tag': 'v0.1.0',
                    'manifest_sha256': release_cache.digest(self.root / 'lake-manifest.json'),
                    'archives': {archive.name: release_cache.digest(archive)}}
        (output / 'build-metadata.json').write_text(json.dumps(metadata))
        real_run = release_cache.run

        def fake_remote(*args, **kwargs):
            if args[:2] == ('git', 'ls-remote'):
                return f'{"b" * 40}\trefs/tags/v0.1.0\n'
            if args[0] == 'gh':
                self.fail('Publishing was attempted for a conflicting tag')
            return real_run(*args, **kwargs)

        with patch.object(release_cache, 'run', side_effect=fake_remote):
            with self.assertRaisesRegex(ValueError, 'another commit'):
                release_cache.publish()


if __name__ == '__main__':
    unittest.main()
