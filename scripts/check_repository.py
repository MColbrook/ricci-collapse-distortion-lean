#!/usr/bin/env python3
"""Check source/evidence integrity and submission structure, without running Lean."""
import argparse
import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
IGNORED = {'.git', '.lake', '.tmp', '.verification', '.venv', '__pycache__'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_code(text):
    """Blank nested comments and string literals while retaining line structure."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                out.extend('  ')
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                out.extend('  ')
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            out.extend('  ')
            i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0:
                end = len(text)
            out.extend(' ' * (end - i))
            i = end
        elif text[i] == '"':
            out.append(' ')
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    out.extend('  ')
                    i += 2
                elif text[i] == '"':
                    out.append(' ')
                    i += 1
                    break
                else:
                    out.append('\n' if text[i] == '\n' else ' ')
                    i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def check(schema=False, upload=False):
    errors = []

    def require(condition, message):
        if not condition:
            errors.append(message)

    def load(name):
        return json.loads((ROOT / name).read_text(encoding='utf-8'))

    inputs = load('evidence/proof-inputs.json')['input_files']
    require(len(inputs) == 1301, 'Expected 1301 exact proof/configuration inputs')
    for name, expected in inputs.items():
        path = ROOT / name
        require(path.is_file() and sha(path) == expected, 'Changed or missing proof input: ' + name)
    paths, symlinks = [], []
    for directory, folders, files in os.walk(ROOT, followlinks=False):
        base = Path(directory)
        symlinks.extend(base / n for n in folders + files if n not in IGNORED and (base / n).is_symlink())
        folders[:] = [n for n in folders if n not in IGNORED and not (base / n).is_symlink()]
        paths.extend(base / n for n in files if (base / n).is_file())
    paths.sort()
    if upload:
        require(not any((ROOT / x).exists() for x in IGNORED), 'Upload folder contains generated or Git directories')
    for path in symlinks:
        require(False, 'Symbolic link: ' + str(path.relative_to(ROOT)))
    require(sum(p.stat().st_size for p in paths) <= 500 * 1024 * 1024, 'Source checkout exceeds 500 MiB')
    forbidden = {'.pdf', '.tex', '.aux', '.bbl', '.blg', '.synctex', '.olean', '.ilean', '.o', '.obj', '.export', '.zip', '.gz', '.bak'}
    for path in paths:
        require(path.suffix.lower() not in forbidden, 'Paper, build, archive or backup artifact: ' + str(path.relative_to(ROOT)))

    lean = {p.relative_to(ROOT).as_posix(): p for p in paths if p.suffix == '.lean'}
    require(set(lean) == {n for n in inputs if n.endswith('.lean')}, 'Distributed Lean set differs from the exact selected source set')
    codes = {}
    for name, path in lean.items():
        text = path.read_text(encoding='utf-8')
        code = lean_code(text)
        codes[name] = code
        require(bool(re.match(r'\s*module\b', code)), 'Missing module header: ' + name)
        require(len(text.splitlines()) <= 10000, 'Lean file exceeds 10000 lines: ' + name)
        if name != 'Challenge.lean':
            require(not re.search(r'\b(sorry|sorryAx|native_decide|ofReduceBool)\b|^\s*(?:public\s+)?axiom\s', code, re.M), 'Forbidden proof hole, axiom or native trust: ' + name)
    challenge = (ROOT / 'Challenge.lean').read_text(encoding='utf-8')
    require(len(challenge.splitlines()) <= 1000 and (ROOT / 'Challenge.lean').stat().st_size <= 100 * 1024, 'Challenge exceeds limits')
    require(len(re.findall(r'\bsorry\b', codes['Challenge.lean'])) == 45, 'Expected 45 deliberate Challenge theorem goals')
    require(not re.search(r'^\s*(?:public\s+)?axiom\s', codes['Challenge.lean'], re.M), 'Custom Challenge axiom')

    modules = {n[:-5].replace('/', '.'): n for n in lean}
    visited, pending = set(), ['Challenge', 'Solution', 'Axioms']
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        require(module in modules, 'Missing owned imported module: ' + module)
        if module not in modules:
            continue
        visited.add(module)
        for line in codes[modules[module]].splitlines():
            match = re.match(r'\s*(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
            if match:
                for imported in match.group(1).split():
                    if imported in modules or imported.startswith('RicciVerification.'):
                        pending.append(imported)
                    if module == 'Challenge':
                        require(not imported.startswith('RicciVerification.'), 'Challenge imports an owned proof supplier')
    require(visited == set(modules), 'Unused owned Lean modules: ' + ', '.join(sorted(set(modules) - visited)))

    config = load('comparator.json')
    require(config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution', 'Unexpected comparison pair')
    require(len(config['theorem_names']) == len(set(config['theorem_names'])) == 45, 'Expected 45 unique targets')
    require(set(config['permitted_axioms']) <= ALLOWED and not config.get('definition_names'), 'Unpermitted axiom or definition exception')
    manifest = load('lake-manifest.json')
    require(len(manifest['packages']) == 10, 'Expected ten pinned dependencies')
    for package in manifest['packages']:
        require(package['type'] == 'git' and bool(re.fullmatch('[0-9a-f]{40}', package['rev'])), 'Dependency is not pinned: ' + package['name'])

    verification = load('evidence/verification.json')
    for name, expected in verification['actual_output_sha256'].items():
        require(sha(ROOT / name) == expected, 'Changed recorded evidence: ' + name)
    requests = re.findall(r'^#print axioms (\S+)\s*$', (ROOT / 'Axioms.lean').read_text(encoding='utf-8'), re.M)
    reports = {}
    counts = Counter()
    axiom_text = (ROOT / 'evidence/axioms.log').read_text(encoding='utf-8')
    # Long dependency lists wrap across lines in Lean's actual printer output.
    for match in re.finditer(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", axiom_text, re.M):
        name = match.group(1)
        axioms = {x.strip() for x in (match.group(2) or '').split(',') if x.strip()}
        counts[name] += 1
        reports[name] = axioms
        require(axioms <= ALLOWED, 'Unpermitted reported axiom for ' + name)
    require(len(requests) == len(set(requests)) == len(reports) == 8027, 'Axiom request/report count mismatch')
    require(set(requests) == set(reports) and all(v == 1 for v in counts.values()), 'Axiom reports are missing, duplicated or unexpected')
    require(set(config['theorem_names']) <= set(reports), 'Selected target absent from explicit axiom reports')
    comp_text = (ROOT / 'evidence/comparator.log').read_text(encoding='utf-8')
    for message in ['con-ron: accepted 102567 declarations (--verified)', 'con-ron kernel accepts the solution', 'nanoda kernel accepts the solution', 'Lean default kernel accepts the solution', 'Your solution is okay!', 'EXIT CODE: 0']:
        require(message in comp_text, 'Missing recorded Comparator success: ' + message)
    control = load('evidence/negative-control.json')
    require(control['expected_rejection_observed'] and control['comparator_exit_code'] == 1, 'Expected negative control not recorded')
    review = load('evidence/author-statement-review.json')
    require(review['reviewer'] == 'Matthew J. Colbrook', 'Author review name mismatch')
    for name, expected in review['files'].items():
        require(sha(ROOT / name) == expected, 'Author statement review input changed: ' + name)
    for report in load('evidence/reviews/coverage.json')['reviews']:
        require(report['ai_authored'] and sha(ROOT / report['report']) == report['sha256'], 'AI review provenance mismatch')

    fidelity = load('evidence/statement-fidelity-review.json')
    for name, expected in fidelity['reviewed_inputs_sha256'].items():
        require(sha(ROOT / name) == expected, 'Statement audit input changed: ' + name)
    require(sha(ROOT / fidelity['detailed_report']) == fidelity['detailed_report_sha256'], 'Statement audit report hash mismatch')
    require({x['declaration'] for x in fidelity['target_assessments']} == set(config['theorem_names']), 'Statement audit target coverage mismatch')
    require(fidelity['numbered_result_count'] == 13 and fidelity['supporting_target_count'] == 32, 'Statement audit scope mismatch')

    for path in paths:
        if path.suffix == '.py':
            ast.parse(path.read_text(encoding='utf-8'), filename=str(path))
        if path.suffix == '.md':
            text = re.sub(r'```.*?```', '', path.read_text(encoding='utf-8'), flags=re.S)
            for target in re.findall(r'\[[^\]]*\]\(([^\s)]+)\)', text):
                if '://' in target or target.startswith('#') or target.startswith('mailto:'):
                    continue
                target = unquote(target.split('#', 1)[0])
                require((path.parent / target).exists(), 'Broken documentation link: ' + str(path.relative_to(ROOT)) + ' -> ' + target)

    schema_valid = None
    if schema:
        import yaml
        from jsonschema import Draft7Validator

        class UniqueLoader(yaml.SafeLoader):
            pass

        def mapping(loader, node, deep=False):
            result = {}
            for key_node, value_node in node.value:
                key = loader.construct_object(key_node, deep=deep)
                if key == '<<' or key in result:
                    raise ValueError('YAML merge or duplicate key: ' + str(key))
                result[key] = loader.construct_object(value_node, deep=deep)
            return result

        UniqueLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, mapping)
        meta = yaml.load((ROOT / 'formalization.yaml').read_text(encoding='utf-8'), Loader=UniqueLoader)
        schema_path = ROOT / 'audit/formalization-v0.4.schema.json'
        require(sha(schema_path) == '25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce', 'Pinned schema hash mismatch')
        validator = Draft7Validator(load('audit/formalization-v0.4.schema.json'))
        schema_errors = list(validator.iter_errors(meta))
        for error in schema_errors:
            errors.append('Metadata schema: ' + '/'.join(map(str, error.absolute_path)) + ': ' + error.message)
        require(meta['project']['authors'] == meta['sources'][0]['authors'] == ['Matthew J. Colbrook'], 'Repository and paper authors differ')
        require(meta['project']['name'] == 'Positive Ricci curvature, collapse, and Euclidean distortion: a Lean formalization', 'Submission title mismatch')
        require(len(meta['status']['main_results']) == 13 and len(meta['alignment']['statements']) == 45, 'Metadata result/target mapping count mismatch')
        require({x['lean'] for x in meta['alignment']['statements']} == set(config['theorem_names']), 'Metadata target mapping mismatch')
        require('author-verified' in meta['review']['status'], 'Missing author statement-review declaration')
        schema_valid = not schema_errors

    sums = ROOT / 'SHA256SUMS'
    if sums.exists():
        recorded = {}
        for line in sums.read_text(encoding='utf-8').splitlines():
            expected, name = line.split('  ', 1)
            recorded[name] = expected
            require((ROOT / name).is_file() and sha(ROOT / name) == expected, 'Distribution manifest mismatch: ' + name)
        require(set(recorded) == {p.relative_to(ROOT).as_posix() for p in paths if p != sums}, 'Distribution manifest file set differs')

    return {'kind': 'Local source/evidence/schema preparation check; no proof execution or hosted Palomar run', 'proof_inputs_checked': len(inputs), 'lean_source_files': len(lean), 'owned_modules_reachable': len(visited), 'compared_targets': 45, 'actual_axiom_reports': len(reports), 'schema_check_requested': schema, 'schema_valid': schema_valid, 'upload_cleanliness_checked': upload, 'errors': errors, 'passed': not errors}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--schema', action='store_true', help='also check YAML with the pinned v0.4 schema; needs requirements-checks.txt')
    parser.add_argument('--upload', action='store_true', help='also require an upload folder without Git/build/cache directories')
    parser.add_argument('--report', type=Path, help='optionally write JSON to this path')
    args = parser.parse_args()
    result = check(args.schema, args.upload)
    output = json.dumps(result, indent=2, ensure_ascii=False) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(output, encoding='utf-8')
    print(output, end='')
    sys.exit(0 if result['passed'] else 1)
