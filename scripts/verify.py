#!/usr/bin/env python3
"""Record fresh pinned Lean checks in an ignored directory; preserve distributed evidence."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / '.verification'


def run(name, argv, expected=0, stdout_path=None):
    OUT.mkdir(exist_ok=True)
    stamp = datetime.datetime.now(datetime.timezone.utc)
    log_path = OUT / (stamp.strftime('%Y%m%dT%H%M%S%fZ-') + name + '.log')
    start = time.monotonic()
    with log_path.open('w', encoding='utf-8') as log:
        log.write('UTC: ' + stamp.isoformat() + '\nCWD: ' + str(ROOT) + '\n')
        log.write('TOOLCHAIN: ' + (ROOT / 'lean-toolchain').read_text().strip() + '\n')
        log.write('$ ' + shlex.join(map(str, argv)) + '\n')
        log.flush()
        if stdout_path:
            with stdout_path.open('w', encoding='utf-8') as exported:
                process = subprocess.run(list(map(str, argv)), cwd=ROOT, stdout=exported, stderr=log)
        else:
            process = subprocess.run(list(map(str, argv)), cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
        seconds = time.monotonic() - start
        log.write(f'\nEXIT CODE: {process.returncode}\nELAPSED SECONDS: {seconds:.3f}\n')
    print(f'{name}: exit {process.returncode}; {log_path.relative_to(ROOT)}', flush=True)
    if process.returncode != expected:
        raise SystemExit(process.returncode or 1)
    return log_path


def prefix():
    return Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'], cwd=ROOT, text=True).strip())


def executable(name, explicit, lean_prefix):
    suffix = '.exe' if os.name == 'nt' else ''
    choices = [explicit, shutil.which(name), lean_prefix / 'bin' / (name + suffix)]
    for choice in choices:
        if choice and Path(choice).is_file():
            return str(Path(choice).resolve())
    raise SystemExit(f'Cannot find {name}; supply its explicit path. See evidence/environment.json for the recorded checker hashes.')


def positive(args):
    lean_prefix = prefix()
    config = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
    config.pop('enable_nanoda', None)
    config['external_kernels'] = {
        'nanoda': [executable('nanoda_bin', args.nanoda, lean_prefix)],
        'con-ron': [executable('con-ron', args.con_ron, lean_prefix)]
    }
    OUT.mkdir(exist_ok=True)
    runtime = OUT / 'comparator-runtime.json'
    runtime.write_text(json.dumps(config, indent=2) + '\n', encoding='utf-8')
    run('comparator', ['lake', 'comparator', '--config', runtime])


def negative():
    original = (ROOT / 'Challenge.lean').read_bytes()
    original_sha = hashlib.sha256(original).hexdigest()
    text = original.decode('utf-8')
    needle = '100 + Real.log (paperU r)'
    if text.count(needle) != 1:
        raise SystemExit('Expected exactly one paperL constant to perturb')
    temporary = OUT / 'negative-control'
    temporary.mkdir(parents=True, exist_ok=True)
    source = temporary / 'ChallengeDrift.lean'
    source.write_text(text.replace(needle, '99 + Real.log (paperU r)'), encoding='utf-8', newline='\n')
    output = ROOT / '.lake/build/lib/lean/ChallengeDrift.olean'
    output.parent.mkdir(parents=True, exist_ok=True)
    run('negative-build', ['lake', 'env', 'lean', '--root=' + str(temporary), '-o', output, source])
    config = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
    if config.get('definition_names'):
        raise SystemExit('The control requires fixed concrete definitions')
    checker = prefix() / 'src/lean/lake/Lake/CLI/Check.lean'
    section = checker.read_text(encoding='utf-8').split('def primitiveTargets', 1)[1].split('def builtinTargets', 1)[0]
    primitives = re.findall(r'^\s*``([A-Za-z0-9_.]+)', section, re.M)
    targets = list(dict.fromkeys(config['theorem_names'] + config['permitted_axioms'] + primitives + ['String.mk', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind']))
    export = temporary / 'ChallengeDrift.export'
    run('negative-export', ['lake', 'env', 'leanexport', 'ChallengeDrift', '--', *targets], stdout_path=export)
    config['challenge_module'] = 'ChallengeDrift'
    runtime = temporary / 'comparator-negative.json'
    runtime.write_text(json.dumps(config, indent=2) + '\n', encoding='utf-8')
    log = run('negative-comparator', ['lake', 'comparator', '--config', runtime, '--challenge-from-export', export], expected=1)
    actual = log.read_text(encoding='utf-8')
    if 'does not match' not in actual or 'RicciVerification.paperL' not in actual:
        raise SystemExit('Comparator failed for a reason other than the expected definition mismatch')
    if hashlib.sha256((ROOT / 'Challenge.lean').read_bytes()).hexdigest() != original_sha:
        raise SystemExit('Original Challenge changed during the control')
    print('Expected paperL 100 -> 99 rejection observed; original Challenge unchanged.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['build', 'axioms', 'comparator', 'negative-control', 'all'])
    parser.add_argument('--nanoda', help='path to nanoda_bin for positive three-kernel comparison')
    parser.add_argument('--con-ron', help='path to con-ron for positive three-kernel comparison')
    args = parser.parse_args()
    # Integrity is inexpensive and does not invoke Lean.
    run('repository-integrity', [sys.executable, ROOT / 'scripts/check_repository.py'])
    if args.mode in ('build', 'all'):
        run('build', ['lake', 'build', 'Solution', 'Challenge', 'Axioms'])
    if args.mode in ('axioms', 'all'):
        run('axioms', ['lake', 'env', 'lean', 'Axioms.lean'])
    if args.mode in ('comparator', 'all'):
        positive(args)
    if args.mode in ('negative-control', 'all'):
        negative()


if __name__ == '__main__':
    main()
