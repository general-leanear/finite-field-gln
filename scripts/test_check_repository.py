"""Regression checks for source ownership and release checks."""

import json
from pathlib import Path
import tempfile
import unittest

from check_repository import declarations, flattened_options, imports, source_violations, violations


class SourceChecks(unittest.TestCase):
    def test_comments_and_strings_are_not_commands(self):
        source = '''/- import Invalid /- namespace Shintani -/ -/
public import FiniteGeneralLinear.Core
namespace FiniteGeneralLinear
def message := "-- /- sorry namespace Glnfq"
-- set_option backward.isDefEq.respectTransparency false
end FiniteGeneralLinear
'''
        self.assertEqual(imports(source), ['FiniteGeneralLinear.Core'])
        self.assertEqual(source_violations('FiniteGeneralLinear.Test', source), [])

    def test_foreign_application_namespace_is_rejected(self):
        errors = source_violations('CarmonThesis.Test', 'namespace Shintani\nend Shintani\n')
        self.assertTrue(any('does not belong' in error for error in errors))
        errors = source_violations('CarmonThesis.Test', '''namespace CarmonThesis
def _root_.Shintani.stray := 0
end CarmonThesis
''')
        self.assertTrue(any('declaration Shintani.stray does not belong' in error
                            for error in errors))

    def test_partial_namespace_end_preserves_parent(self):
        source = '''namespace CarmonThesis.Shalika.RectangularFilling.Tail
end Tail
namespace FillingRoot
end FillingRoot
end CarmonThesis.Shalika.RectangularFilling
'''
        self.assertEqual(source_violations('CarmonThesis.Shalika.Test', source), [])

    def test_application_subdirectory_namespace_is_required(self):
        for module, namespace in (
                ('GinzburgKaplan.Comparison.Test', 'GinzburgKaplan.RectangularCycle'),
                ('GinzburgKaplan.Appendix.Test', 'GinzburgKaplan'),
                ('CarmonThesis.Shalika.Test', 'CarmonThesis.Speh'),
                ('LocalFactors.JPSS.Test', 'LocalFactors.Shahidi'),
                ('MacdonaldCorrespondence.SpehComparison.Test', 'MacdonaldCorrespondence')):
            with self.subTest(module=module):
                source = f'namespace {namespace}\ntheorem t : True := by trivial\nend {namespace}\n'
                self.assertTrue(source_violations(module, source))
        self.assertEqual(source_violations('GinzburgKaplan.Comparison.Test',
                         'namespace GinzburgKaplan.Comparison.RectangularCycle\n'
                         'theorem t : True := by trivial\n'
                         'end GinzburgKaplan.Comparison.RectangularCycle\n'), [])
        self.assertEqual(source_violations('LocalFactors.GodementJacquet.Test',
                         'namespace LocalFactors\nnamespace GodementJacquet\n'
                         'theorem t : True := by trivial\n'
                         'end GodementJacquet\nend LocalFactors\n'), [])

    def test_namespace_end_must_match(self):
        errors = source_violations('LocalFactors.Shahidi.Test',
                                   'namespace LocalFactors.Shahidi\n'
                                   'end LocalFactors.Shahidi.GenericDatum\n')
        self.assertTrue(any('mismatched end' in error for error in errors))
        self.assertEqual(source_violations('LocalFactors.Shahidi.Test',
                         'namespace LocalFactors.Shahidi\nsection Examples\n'
                         'end Examples\nend LocalFactors.Shahidi\n'), [])
        self.assertEqual(source_violations('LocalFactors.Shahidi.Test',
                         'namespace LocalFactors.Shahidi\nsection Examples.Inner\n'
                         'end Inner\nsection Another\nend\nend LocalFactors.Shahidi\n'), [])

    def test_scoped_compatibility_switch_is_rejected(self):
        for option in ('backward.isDefEq.respectTransparency false',
                       'backward.isDefEq.respectTransparency.types false',
                       'maxSynthPendingDepth 3'):
            with self.subTest(option=option):
                errors = source_violations('FiniteGeneralLinear.Test',
                                           f'set_option {option} in\ntheorem t : True := by trivial')
                self.assertTrue(any('elaborator overrides' in error for error in errors))

    def test_placeholder_is_rejected(self):
        errors = source_violations('FiniteGeneralLinear.Test', 'theorem t : False := by sorry')
        self.assertTrue(any('proof placeholder' in error for error in errors))

    def test_release_checks_and_resource_limits(self):
        for option in ('linter.unusedSimpArgs false', 'warningAsError false',
                       'maxHeartbeats 0', 'maxRecDepth 100000'):
            with self.subTest(option=option):
                self.assertTrue(source_violations('FiniteGeneralLinear.Test',
                                                 f'set_option {option}\n'))
        errors = source_violations('FiniteGeneralLinear.Test', '''namespace FiniteGeneralLinear
set_option maxHeartbeats 400000 in
theorem t : True := by trivial
end FiniteGeneralLinear
''')
        self.assertTrue(any('lakefile.toml' in error for error in errors))
        self.assertEqual(flattened_options({'weak': {'linter': {'style': False}}}),
                         {'weak.linter.style': False})

    def test_declaration_names_track_sections_and_private_scopes(self):
        source = '''namespace CarmonThesis.Shalika.Tail
section
private def internal := 0
theorem first : True := by trivial
end
end Tail
namespace Filling
def second := 0
def _root_.CarmonThesis.explicitRoot := 0
end Filling
end CarmonThesis.Shalika
'''
        self.assertEqual([name for name, _ in declarations(source)], [
            'CarmonThesis.Shalika.Tail.first', 'CarmonThesis.Shalika.Filling.second',
            'CarmonThesis.explicitRoot',
        ])


class RepositoryChecks(unittest.TestCase):
    def test_orphan_source_and_stale_documentation_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'lean-toolchain').write_text('leanprover/lean4:v4.36.0-rc1\n')
            (root / 'lakefile.toml').write_text('''name = "CarmonThesis"
[[lean_lib]]
name = "CarmonThesis"
roots = []
globs = ["CarmonThesis"]
''')
            (root / 'lake-manifest.json').write_text(json.dumps({
                'name': 'CarmonThesis', 'packages': [],
            }))
            (root / 'CarmonThesis.lean').write_text('module\n')
            self.assertEqual(violations(root), [])
            config = root / 'lakefile.toml'
            config.write_text(config.read_text() + '\n[leanOptions]\nmaxHeartbeats = 800000\n')
            self.assertEqual(violations(root), [])
            config.write_text(config.read_text().replace('800000', '0'))
            self.assertTrue(any('positive finite integer' in error for error in violations(root)))
            config.write_text(config.read_text().replace('maxHeartbeats = 0',
                                                        'maxHeartbeats = 800000'))
            (root / 'Lost.lean').write_text('module\n')
            (root / 'README.md').write_text('[Old module](Carmon/Old.lean)\n')
            errors = violations(root)
            self.assertTrue(any('Lake does not build Lost' in error for error in errors))
            self.assertTrue(any('missing link target Carmon/Old.lean' in error for error in errors))
            (root / 'Lost.lean').write_text('namespace CarmonThesis\ndef duplicate := 1\n')
            (root / 'CarmonThesis.lean').write_text(
                'namespace CarmonThesis\ndef duplicate := 0\n')
            errors = violations(root)
            self.assertTrue(any('duplicate declaration CarmonThesis.duplicate' in error
                                for error in errors))




class ModuleHeaderChecks(unittest.TestCase):
    def test_docstring_and_duplicate_imports_without_copyright(self):
        from check_repository import module_header_violations
        good = 'module\npublic import Mathlib.Data.Nat.Basic\n/-! # Example -/\nnamespace Example\nend Example\n'
        self.assertEqual(module_header_violations('Example', good), [])
        duplicate = good.replace('public import Mathlib.Data.Nat.Basic\n',
                                 'public import Mathlib.Data.Nat.Basic\n' * 2)
        self.assertTrue(any('duplicate import' in e for e in module_header_violations('Example', duplicate)))
        self.assertTrue(any('module docstring' in e for e in module_header_violations('Example',
                            good.replace('/-! # Example -/\n', ''))))
        self.assertEqual(module_header_violations('Example',
                         'module\npublic import Example.Other\nimport all Example.Other\n'), [])

    def test_only_header_linter_can_be_disabled(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'lean-toolchain').write_text('leanprover/lean4:v4.36.0-rc1\n')
            config = root / 'lakefile.toml'
            base = 'name = "CarmonThesis"\n[leanOptions]\nweak.linter.style.header = false\n[[lean_lib]]\nname = "CarmonThesis"\nroots = []\nglobs = ["CarmonThesis"]\n'
            config.write_text(base)
            (root / 'lake-manifest.json').write_text(json.dumps({'name': 'CarmonThesis', 'packages': []}))
            (root / 'CarmonThesis.lean').write_text('module\n')
            self.assertEqual(violations(root), [])
            for option in ['weak.linter.unusedVariables = false', 'warningAsError = false']:
                config.write_text(base.replace('weak.linter.style.header = false', option))
                self.assertTrue(any('disabled release checks' in e for e in violations(root)))


if __name__ == '__main__':
    unittest.main()
