"""Release guards must follow the vinit-lean-4.37.1 tag and reject conflicting revisions."""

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
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.37.1\n')
        self.git('add', '.')
        self.git('commit', '--quiet', '-m', 'Initial commit')
        (self.root / 'Example.lean').write_text('def value := 1\n')
        self.git('add', '.')
        self.git('commit', '--quiet', '-m', 'init')
        self.commit = self.git('rev-parse', 'HEAD')
        self.git('tag', 'vinit-lean-4.37.1')
        self.addCleanup(patch.stopall)
        patch.object(release_cache, 'ROOT', self.root).start()
        patch.dict(os.environ, {'GITHUB_SHA': self.commit, 'GITHUB_REF': 'refs/tags/vinit-lean-4.37.1',
                                'GITHUB_EVENT_NAME': 'push',
                                'GITHUB_REPOSITORY': 'example/project'}).start()

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), *args], text=True).strip()

    def test_accepts_source_init_above_github_init(self):
        self.assertEqual(release_cache.checked_release_tag(), 'vinit-lean-4.37.1')

    def test_rejects_uncommitted_sources(self):
        (self.root / 'Example.lean').write_text('def value := 2\n')
        with self.assertRaisesRegex(ValueError, 'clean source tree'):
            release_cache.checked_release_tag()

    def test_rejects_commit_that_differs_from_the_tag(self):
        self.git('commit', '--quiet', '--allow-empty', '-m', 'Later change')
        with patch.dict(os.environ, {'GITHUB_SHA': self.git('rev-parse', 'HEAD')}):
            with self.assertRaisesRegex(ValueError, 'vinit-lean-4.37.1 tag'):
                release_cache.checked_release_tag()

    def test_accepts_a_tagged_workflow_followup_commit(self):
        self.git('commit', '--quiet', '--allow-empty', '-m', 'Correct release trigger')
        self.git('tag', '--force', 'vinit-lean-4.37.1')
        with patch.dict(os.environ, {'GITHUB_SHA': self.git('rev-parse', 'HEAD')}):
            self.assertEqual(release_cache.checked_release_tag(), 'vinit-lean-4.37.1')

    def test_branch_named_vinit_cannot_replace_the_tag(self):
        self.git('tag', '--delete', 'vinit-lean-4.37.1')
        self.git('branch', 'vinit-lean-4.37.1')
        with self.assertRaisesRegex(ValueError, 'vinit-lean-4.37.1 tag'):
            release_cache.checked_release_tag()

    def test_publishing_from_main_is_rejected(self):
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            with self.assertRaisesRegex(ValueError, 'only be published from the vinit-lean-4.37.1 tag'):
                release_cache.publish()

    def test_tag_push_checks_and_publishes(self):
        self.assertEqual(release_cache.workflow_mode(), (True, True))

    def test_matching_main_push_skips_the_duplicate_build(self):
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (False, False))

    def test_normal_main_update_runs_checks_without_publishing(self):
        self.git('commit', '--quiet', '--allow-empty', '-m', 'Ordinary source update')
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (True, False))

    def test_pull_request_always_checks_without_publishing(self):
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'pull_request',
                                    'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (True, False))

    def test_manual_main_check_runs_without_publishing(self):
        with patch.dict(os.environ, {'GITHUB_EVENT_NAME': 'workflow_dispatch',
                                    'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (True, False))

    def test_rejects_wrong_workflow_commit(self):
        with patch.dict(os.environ, {'GITHUB_SHA': 'a' * 40}):
            with self.assertRaisesRegex(ValueError, 'workflow commit'):
                release_cache.checked_release_tag()

    def test_resolves_annotated_and_lightweight_release_tags(self):
        lightweight = f'{self.commit}\trefs/tags/vinit-lean-4.37.1\n'
        self.assertEqual(release_cache.release_commit(lightweight, 'vinit-lean-4.37.1'), self.commit)
        annotated = f'{"a" * 40}\trefs/tags/vinit-lean-4.37.1\n{self.commit}\trefs/tags/vinit-lean-4.37.1^{{}}\n'
        self.assertEqual(release_cache.release_commit(annotated, 'vinit-lean-4.37.1'), self.commit)
        self.assertIsNone(release_cache.release_commit('', 'vinit-lean-4.37.1'))

    def test_rejects_conflicting_remote_tag_before_publishing(self):
        output = self.root / '.lake/release-cache'
        output.mkdir(parents=True)
        archive = output / 'Example.tar.gz'
        archive.write_bytes(b'checked archive fixture')
        metadata = {'commit': self.commit, 'tag': 'vinit-lean-4.37.1',
                    'manifest_sha256': release_cache.digest(self.root / 'lake-manifest.json'),
                    'archives': {archive.name: release_cache.digest(archive)}}
        (output / 'build-metadata.json').write_text(json.dumps(metadata))
        real_run = release_cache.run

        def fake_remote(*args, **kwargs):
            if args[:2] == ('git', 'ls-remote'):
                return f'{"b" * 40}\trefs/tags/vinit-lean-4.37.1\n'
            if args[0] == 'gh':
                self.fail('Publishing was attempted for a conflicting tag')
            return real_run(*args, **kwargs)

        with patch.object(release_cache, 'run', side_effect=fake_remote):
            with self.assertRaisesRegex(ValueError, 'another commit'):
                release_cache.publish()


    def test_initial_main_before_tag_skips_duplicate_build(self):
        self.git('tag', '--delete', 'vinit-lean-4.37.1')
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (False, False))

    def test_later_commit_named_init_still_runs_checks(self):
        self.git('commit', '--quiet', '--allow-empty', '-m', 'init')
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (True, False))

    def test_release_inventory_includes_both_library_roots(self):
        (self.root / 'lakefile.toml').write_text(
            'name = "Example"\n[[lean_lib]]\nname = "Example"\nroots = []\n'
            'globs = ["Example", "Example.+", "Comparison", "Comparison.+"]\n')
        (self.root / 'Example').mkdir()
        (self.root / 'Example/Complete.lean').write_text('import Comparison.Proof\n')
        (self.root / 'Comparison.lean').write_text('import Comparison.Proof\n')
        (self.root / 'Comparison').mkdir()
        (self.root / 'Comparison/Proof.lean').write_text('def proof := True\n')
        self.assertEqual(release_cache.library_modules(),
                         ['Comparison', 'Comparison.Proof', 'Example', 'Example.Complete'])

    def test_release_inventory_rejects_missing_root(self):
        (self.root / 'lakefile.toml').write_text(
            'name = "Example"\n[[lean_lib]]\nname = "Example"\nglobs = ["Missing"]\n')
        with self.assertRaisesRegex(ValueError, 'Missing library module'):
            release_cache.library_modules()



    def test_planned_release_main_before_tag_skips_duplicate_build(self):
        self.git('tag', '--delete', 'vinit-lean-4.37.1')
        self.git('commit', '--quiet', '--allow-empty', '-m',
                 'Upgrade to Lean 4.37.1\n\nRelease-Tag: vinit-lean-4.37.1')
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (False, False))

    def test_wrong_release_trailer_does_not_skip_checks(self):
        self.git('commit', '--quiet', '--allow-empty', '-m',
                 'Ordinary update\n\nRelease-Tag: vinit-lean-9.9.9')
        with patch.dict(os.environ, {'GITHUB_REF': 'refs/heads/main'}):
            self.assertEqual(release_cache.workflow_mode(), (True, False))

    def test_tag_rejects_wrong_toolchain(self):
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.36.0-rc1\n')
        self.git('add', 'lean-toolchain')
        self.git('commit', '--quiet', '-m', 'Wrong toolchain')
        self.git('tag', '--force', 'vinit-lean-4.37.1')
        with patch.dict(os.environ, {'GITHUB_SHA': self.git('rev-parse', 'HEAD')}):
            with self.assertRaisesRegex(ValueError, 'Lean 4.37.1 toolchain'):
                release_cache.checked_release_tag()


if __name__ == '__main__':
    unittest.main()
