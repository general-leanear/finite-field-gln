#!/usr/bin/env python3
"""Check one split repository and the source boundaries of its local dependencies."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
IGNORED = {'vendor', 'scripts', 'experiments', 'docbuild', '__pycache__'}
PROJECT_PREFIXES = {
    'Macdonald', 'FiniteGeneralLinear', 'MacdonaldCorrespondence', 'LocalFactors',
    'CarmonThesis', 'CarmonZelingher', 'GinzburgKaplan', 'Shintani', 'ShintaniLift',
    'ExplicitGamma',
}
# Extensions of existing upstream types keep the upstream namespace. Application
# namespaces otherwise follow the module root, including Examples modules.
UPSTREAM_NAMESPACES = {
    'Macdonald': {'ClassFun', 'FDRep', 'Subgroup', 'Int', 'LinearChar', 'Representation'},
}
TYPE_EXTENSIONS = {
    'Shintani.Parameters.SchurFamilySupport': {'MacdonaldCorrespondence'},
    'Shintani.Parameters.SchurFamilyBaseChange': {'MacdonaldCorrespondence'},
    'Shintani.Parameters.GlobalRefinement': {'MacdonaldCorrespondence'},
    'Shintani.Parameters.CuspidalEigenvaluePairing': {'MacdonaldCorrespondence.CuspidalCharacterLabel'},
    'Shintani.Parameters.CuspidalFieldTwists': {'MacdonaldCorrespondence.CuspidalCharacterLabel'},
    'Shintani.Parameters.CuspidalFieldIsomorphisms': {'MacdonaldCorrespondence.CuspidalCharacterLabel'},
    'Shintani.Parameters.RelativeFieldIsomorphisms': {'MacdonaldCorrespondence.CuspidalCharacterLabel'},
}


def lean_code(source: str) -> str:
    """Remove nested comments and string contents, preserving line numbers."""
    text = []
    index = depth = 0
    string = False
    while index < len(source):
        if string:
            if source[index] == '\\':
                text.extend('  ')
                index += 2
                continue
            if source[index] == '"':
                string = False
            text.append('\n' if source[index] == '\n' else ' ')
            index += 1
        elif not depth and source[index] == '"':
            string = True
            text.append(' ')
            index += 1
        elif source.startswith('/-', index):
            depth += 1
            text.extend('  ')
            index += 2
        elif depth and source.startswith('-/', index):
            depth -= 1
            index += 2
        elif depth:
            if source[index] == '\n':
                text.append('\n')
            index += 1
        elif source.startswith('--', index):
            end = source.find('\n', index)
            index = len(source) if end < 0 else end
        else:
            text.append(source[index])
            index += 1
    return ''.join(text)


def imports(source: str) -> list[str]:
    """Read Lean imports, including import-all, without reading nested comments."""
    pattern = r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\n]+)'
    return [name for match in re.finditer(pattern, lean_code(source), re.M)
            for name in match[1].split()]


def source_violations(module: str, source: str) -> list[str]:
    errors = []
    code = lean_code(source)
    forbidden = r'\bset_option\s+(?:backward\.[\w.]+\s+false|maxSynthPendingDepth\s+\d+)'
    for match in re.finditer(forbidden, code):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{module}:{line}: replace elaborator overrides with explicit proofs')
    for match in re.finditer(
            r'\bset_option\s+(?:linter\.[\w.]+|warningAsError)\s+false', code):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{module}:{line}: disabled release check')
    for match in re.finditer(r'\bset_option\s+maxHeartbeats\s+\d+', code):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{module}:{line}: configure heartbeat budgets in lakefile.toml')
    for match in re.finditer(
            r'^[ \t]*set_option\s+maxRecDepth\s+\d+[ \t]*$', code, re.M):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{module}:{line}: resource limits must be scoped to one declaration')
    for match in re.finditer(r'\b(?:sorry|admit)\b|^\s*(?:private\s+)?axiom\s', code, re.M):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{module}:{line}: proof placeholder or project axiom')
    for match in re.finditer(r'\b(?:Glnfq|GreenDependent)(?:\.|\b)', code):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{module}:{line}: obsolete shared namespace {match[0]}')
    root = module.split('.')[0]
    parts = module.split('.')
    namespace_root = root
    if ((root in {'LocalFactors', 'CarmonThesis'} and len(parts) > 2) or
            module.startswith(('GinzburgKaplan.Appendix', 'GinzburgKaplan.Comparison',
                               'MacdonaldCorrespondence.SpehComparison'))):
        namespace_root = '.'.join(parts[:2])
    allowed = {namespace_root} | UPSTREAM_NAMESPACES.get(root, set()) | TYPE_EXTENSIONS.get(module, set())
    for name, line in declarations(source):
        if not any(name == prefix or name.startswith(prefix + '.') for prefix in allowed):
            errors.append(f'{module}:{line}: declaration {name} does not belong to {namespace_root}')
    # Named sections and namespaces share Lean's `end` command. Track both so
    # reopening a foreign namespace later in a file is also checked.
    scope = []
    command = r'^[ \t]*(?:@\[[^\n]*\][ \t]*)?(?:(?:public|noncomputable|meta)[ \t]+)*(namespace[ \t]+(\S+)|section(?:[ \t]+\S+)?|end(?:[ \t]+\S+)?)[ \t]*$'
    for match in re.finditer(command, code, re.M):
        word, name = match[1], match[2]
        current = scope[-1][1] if scope else ''
        if word.startswith('namespace'):
            namespace = current + '.' + name if current else name
            for part in name.split('.'):
                current = current + '.' + part if current else part
                scope.append(('namespace', current, part))
            if not any(namespace == prefix or namespace.startswith(prefix + '.') or
                       prefix.startswith(namespace + '.') for prefix in allowed):
                errors.append(f'{module}: namespace {namespace} does not belong to {namespace_root}')
        elif word.startswith('section'):
            scope.append(('section', current, word.split()[1] if len(word.split()) > 1 else ''))
        elif scope:
            closing = word.split()[1] if len(word.split()) > 1 else ''
            count = len(closing.split('.')) if closing else 1
            if scope[-1][0] == 'section':
                count = 1
                matches = (not closing or closing == scope[-1][2] or
                           scope[-1][2].endswith('.' + closing))
            else:
                matches = not closing or current == closing or current.endswith('.' + closing)
            if not matches:
                line = code.count('\n', 0, match.start()) + 1
                errors.append(f'{module}:{line}: mismatched end {closing} in {current}')
            del scope[-count:]
    return errors


def module_header_violations(module: str, source: str) -> list[str]:
    """Check module documentation and imports independently of legal notices."""
    errors = []
    code = lean_code(source)
    seen = set()
    first_command = None
    for number, line in enumerate(code.splitlines(), 1):
        text = line.strip()
        if not text or text in {'module', 'prelude'}:
            continue
        match = re.fullmatch(r'((?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?)(.+)', text)
        if match:
            modifiers = ' '.join(match[1].split())
            for target in match[2].split():
                key = (modifiers, target)
                if key in seen:
                    errors.append(f'{module}:{number}: duplicate import {target}')
                seen.add(key)
        elif first_command is None:
            first_command = number
    if first_command is not None:
        preceding = '\n'.join(source.splitlines()[:first_command - 1])
        if '/-!' not in preceding:
            errors.append(f'{module}:{first_command}: add a module docstring after the imports')
    return errors


def declarations(source: str) -> list[tuple[str, int]]:
    """Collect public declaration names across dotted namespaces and sections."""
    result = []
    scope = []
    for number, line in enumerate(lean_code(source).splitlines(), 1):
        text = re.sub(r'^@\[[^\n]*\]\s*', '', line.strip())
        command = re.fullmatch(
            r'(?:(?:public|noncomputable|meta)\s+)*'
            r'(namespace\s+(\S+)|section(?:\s+\S+)?|end(?:\s+\S+)?)', text)
        current = scope[-1][1] if scope else ''
        if command:
            word, name = command[1], command[2]
            if name:
                for part in name.split('.'):
                    current = current + '.' + part if current else part
                    scope.append(('namespace', current))
            elif word.startswith('section'):
                scope.append(('section', current))
            elif scope:
                count = len(word.split()[1].split('.')) if len(word.split()) > 1 else 1
                if scope[-1][0] == 'section':
                    count = 1
                del scope[-count:]
            continue
        declaration = re.match(
            r'((?:(?:noncomputable|private|public|protected|unsafe)\s+)*)'
            r'(?:def|abbrev|opaque|theorem|lemma|structure|class|inductive)\s+([\w.\']+)',
            text)
        if declaration and 'private' not in declaration[1].split():
            name = declaration[2]
            if name.startswith('_root_.'):
                name = name[len('_root_.'):]
            elif current:
                name = current + '.' + name
            result.append((name, number))
    return result


def sources(root: Path) -> dict[str, Path]:
    result = {}
    for directory, subdirs, files in os.walk(root):
        subdirs[:] = sorted(n for n in subdirs if not n.startswith('.') and n not in IGNORED)
        for filename in sorted(files):
            if filename.endswith('.lean'):
                path = Path(directory) / filename
                name = '.'.join(path.relative_to(root).with_suffix('').parts)
                result[name] = path
    return result


def packages(root: Path) -> dict[str, tuple[Path, dict]]:
    result = {}
    visiting = set()

    def visit(path):
        path = path.resolve()
        config = tomllib.loads((path / 'lakefile.toml').read_text())
        name = config['name']
        data = {'package': name, 'dependencies': {
            requirement['name']: requirement['path']
            for requirement in config.get('require', [])
            if 'path' in requirement and Path(requirement['path']).parts[0] == '..'
        }}
        if name in visiting:
            raise ValueError(f'Cyclic package dependency at {name}')
        if name in result:
            if result[name][0] != path:
                raise ValueError(f'Two checkouts provide package {name}')
            return
        visiting.add(name)
        for dependency, relative in data['dependencies'].items():
            target = (path / relative).resolve()
            if not (target / 'lakefile.toml').is_file():
                raise ValueError(f'{name}: missing dependency {dependency} at {target}')
            visit(target)
            if dependency not in result or result[dependency][0] != target:
                raise ValueError(f'{name}: dependency {dependency} has the wrong package name')
        visiting.remove(name)
        result[name] = (path, data)

    visit(root)
    return result


def matches(glob: str, module: str) -> bool:
    return module.startswith(glob[:-2] + '.') if glob.endswith('.+') else glob == module


def flattened_options(options: dict, prefix: str = '') -> dict:
    result = {}
    for name, value in options.items():
        key = prefix + name
        if isinstance(value, dict):
            result.update(flattened_options(value, key + '.'))
        else:
            result[key] = value
    return result


def documentation_violations(root: Path) -> list[str]:
    errors = []
    for directory, subdirs, files in os.walk(root):
        subdirs[:] = [name for name in subdirs if not name.startswith('.') and name not in IGNORED]
        for filename in files:
            if not filename.endswith('.md'):
                continue
            path = Path(directory) / filename
            for match in re.finditer(r'\[[^\]\n]*\]\(([^)]+)\)', path.read_text()):
                target = match[1].split('#')[0]
                if not target or re.match(r'[A-Za-z][A-Za-z0-9+.-]*:', target):
                    continue
                if not (path.parent / target).exists():
                    errors.append(f'{path.relative_to(root)}: missing link target {target}')
    return errors


def violations(root: Path) -> list[str]:
    errors = []
    try:
        projects = packages(root)
    except (ValueError, OSError) as error:
        return [str(error)]
    owned = {}
    declared = {}
    graph = {}
    configurations = {}
    for package, (path, data) in projects.items():
        config = tomllib.loads((path / 'lakefile.toml').read_text())
        configurations[package] = config
        errors.extend(f'{package}: {error}' for error in documentation_violations(path))
        options = flattened_options(config.get('leanOptions', {}))
        if 'maxSynthPendingDepth' in options or any(
                key.startswith('backward.') and value is False for key, value in options.items()):
            errors.append(f'{package}: package-wide elaborator compatibility overrides')
        if 'maxRecDepth' in options:
            errors.append(f'{package}: recursion limits must be scoped to declarations')
        budget = options.get('maxHeartbeats', 200000)
        if type(budget) is not int or budget <= 0:
            errors.append(f'{package}: heartbeat budget must be a positive finite integer')
        if any(value is False and (name == 'warningAsError' or
                   (name.removeprefix('weak.').startswith('linter.') and
                    name.removeprefix('weak.') != 'linter.style.header'))
               for name, value in options.items()):
            errors.append(f'{package}: disabled release checks in package options')
        if (path / 'lean-toolchain').read_text() != (root / 'lean-toolchain').read_text():
            errors.append(f'{package}: toolchain disagrees with the root package')
        libraries = config['lean_lib']
        globs = [glob for library in libraries for glob in library.get('globs', [])]
        for module, source in sources(path).items():
            if module in owned:
                errors.append(f'{module}: owned by both {owned[module]} and {package}')
            owned[module] = package
            content = source.read_text()
            for name, line in declarations(content):
                location = f'{module}:{line}'
                if name in declared:
                    errors.append(f'{location}: duplicate declaration {name}; '
                                  f'also declared at {declared[name]}')
                else:
                    declared[name] = location
            graph[module] = imports(content)
            errors.extend(source_violations(module, content))
            if options.get('weak.linter.style.header', options.get('linter.style.header')) is False:
                errors.extend(module_header_violations(module, content))
            if not any(matches(glob, module) for glob in globs):
                errors.append(f'{package}: Lake does not build {module}')
        manifest_file = path / 'lake-manifest.json'
        if not manifest_file.is_file():
            errors.append(f'{package}: missing Lake manifest; run lake update')
        else:
            manifest = json.loads(manifest_file.read_text())
            if manifest['name'] != package:
                errors.append(f'{package}: manifest has the wrong root name')
            locked = {dep['name']: dep for dep in manifest.get('packages', [])}
            for requirement in config.get('require', []):
                dep = locked.get(requirement['name'])
                if dep is None or dep.get('inherited', False):
                    errors.append(f'{package}: missing direct lock for {requirement["name"]}')
                elif 'path' in requirement and (
                        dep['type'] != 'path' or
                        (path / dep['dir']).resolve() != (path / requirement['path']).resolve()):
                    errors.append(f'{package}: wrong locked path for {requirement["name"]}')
            for dep in manifest.get('packages', []):
                if dep['type'] == 'git' and not re.fullmatch('[0-9a-f]{40}', dep['rev']):
                    errors.append(f'{package}: dependency {dep["name"]} is not pinned to a commit')
                if dep['name'] == 'mathlib' and dep['rev'] != '625d8914199bc567cca9b91f90e8e5afafa5ae51':
                    errors.append(f'{package}: Mathlib revision changed')
    closures = {}

    def dependency_closure(name):
        if name not in closures:
            closures[name] = {name}
            for dependency in projects[name][1]['dependencies']:
                closures[name] |= dependency_closure(dependency)
        return closures[name]

    for module, targets in graph.items():
        package = owned[module]
        for target in targets:
            if target.split('.')[0] not in PROJECT_PREFIXES:
                continue
            if target not in owned:
                errors.append(f'{module}: missing project module {target}')
            elif owned[target] not in dependency_closure(package):
                errors.append(f'{module}: reverse dependency on {owned[target]} ({target})')
            if module == 'GinzburgKaplan' or module.startswith('GinzburgKaplan.'):
                parts = module.split('.')
                section = parts[1] if len(parts) > 1 else ''
                if section not in {'Appendix', 'Comparison'} and target.startswith(('GinzburgKaplan.Appendix', 'GinzburgKaplan.Comparison')):
                    errors.append(f'{module}: manuscript depends on the separate {target} extension')
                if section == 'Appendix' and target.startswith('GinzburgKaplan.Comparison'):
                    errors.append(f'{module}: Appendix depends on the additional comparison')
    # Shared Lean namespaces must resolve to exactly one package per module.
    for module, owner in owned.items():
        claims = []
        for name, config in configurations.items():
            for library in config['lean_lib']:
                roots = library.get('roots', [library['name']])
                if any(module == p or module.startswith(p + '.') for p in roots) or any(matches(p, module) for p in library.get('globs', [])):
                    claims.append(name)
        if claims != [owner]:
            errors.append(f'{module}: Lake ownership is {claims}, expected only {owner}')
    visiting, visited = set(), set()

    def visit(module):
        if module in visiting:
            errors.append(f'{module}: cyclic module import')
        elif module not in visited:
            visiting.add(module)
            for target in graph[module]:
                if target in graph:
                    visit(target)
            visiting.remove(module)
            visited.add(module)

    for module in graph:
        visit(module)
    return errors


def lean_arguments(root: Path) -> list[str]:
    """Use the package's finite budget and implicit-variable policy for temporary drivers."""
    config = tomllib.loads((root / 'lakefile.toml').read_text())
    options = flattened_options(config.get('leanOptions', {}))
    return ['-DwarningAsError=true',
            f'-DmaxHeartbeats={options.get("maxHeartbeats", 200000)}',
            f'-DautoImplicit={str(options.get("autoImplicit", True)).lower()}',
            f'-DrelaxedAutoImplicit={str(options.get("relaxedAutoImplicit", False)).lower()}']


def audit(root: Path, projects: dict) -> None:
    modules = sorted(module for path, _ in projects.values() for module in sources(path))
    selected = ', '.join('`' + name for name in sorted({m.split('.')[0] for m in modules}))
    body = '''
public meta import Batteries.Tactic.Lint
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

public meta section
open Lean Elab Command

elab "#audit_repository" : command => do
  let env ← getEnv
  let prefixes : Array Name := #[MODULES]
  let decls := (← liftCoreM Batteries.Tactic.Lint.getAllDecls).filter fun name =>
    match env.getModuleIdxFor? name with
    | some index => prefixes.any (·.isPrefixOf env.header.moduleNames[index]!)
    | none => false
  if decls.isEmpty then
    throwError "No project declarations were found."
  for name in decls do
    for axiomName in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on forbidden axiom {axiomName}"
  logInfo m!"Axiom audit passed for {decls.size} declarations, including private and generated declarations."

#audit_repository
'''.replace('MODULES', selected)
    with tempfile.TemporaryDirectory(prefix='lean-repository-audit-') as directory:
        driver = Path(directory) / 'Check.lean'
        driver.write_text('module\n\n' + ''.join(f'import all {m}\n' for m in modules) + body)
        subprocess.run(['lake', 'env', 'lean', *lean_arguments(root), str(driver)],
                       cwd=root, check=True)


def check_documentation(root: Path) -> None:
    """Compile every complete Lean example in project-owned Markdown files."""
    count = 0
    with tempfile.TemporaryDirectory(prefix='lean-documentation-') as directory:
        for path in sorted(root.rglob('*.md')):
            if any(part.startswith('.') or part in IGNORED for part in path.relative_to(root).parts):
                continue
            for index, match in enumerate(re.finditer(r'```lean\s*\n(.*?)```', path.read_text(), re.S)):
                block = match[1]
                if not imports(block):
                    raise ValueError(f'{path}: Lean examples must include their imports')
                driver = Path(directory) / f'Example{count}.lean'
                driver.write_text(block)
                print(f'Checking {path.relative_to(root)} example {index + 1}', flush=True)
                subprocess.run(['lake', 'env', 'lean', *lean_arguments(root), str(driver)],
                               cwd=root, check=True)
                count += 1
    print(f'{count} documentation examples passed.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--structure-only', action='store_true')
    parser.add_argument('--build-only', action='store_true')
    parser.add_argument('--documentation-only', action='store_true')
    arguments = parser.parse_args()
    errors = violations(ROOT)
    if errors:
        raise SystemExit('\n'.join(errors))
    print('Dependency locks, module ownership, import boundaries, and acyclic dependencies passed.', flush=True)
    if arguments.structure_only:
        return
    if arguments.documentation_only:
        check_documentation(ROOT)
        return
    # The audit imports every project module in the dependency closure.
    projects = packages(ROOT)
    all_modules = sorted({module for path, _ in projects.values() for module in sources(path)})
    subprocess.run(['lake', '--wfail', 'build', *all_modules], cwd=ROOT, check=True)
    if not arguments.build_only:
        audit(ROOT, projects)
        check_documentation(ROOT)
        if (ROOT / 'Shintani/Parameters/Audit.lean').is_file():
            helpers = ['Macdonald.CharacteristicMap.' + name for name in ['EigenvalueGeneration', 'SchurClassification', 'PrimitivePairing', 'CuspidalPairing', 'CuspidalEigenvaluePairing', 'CuspidalProducts']]
            helpers.append('Macdonald.HallLittlewood.GreenPolynomialSums')
            subprocess.run(['lake', '--wfail', 'build', *helpers], cwd=ROOT, check=True)
            with tempfile.TemporaryDirectory(prefix='shintani-helpers-') as directory:
                driver = Path(directory) / 'Helpers.lean'
                driver.write_text('module\nimport all Shintani.Parameters.Audit\n' + ''.join(f'import all {m}\n' for m in helpers) + '#audit_macdonald_helpers_no_explicit_values\n')
                subprocess.run(['lake', 'env', 'lean', *lean_arguments(ROOT), str(driver)],
                               cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
