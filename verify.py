#!/usr/bin/env python3
"""Full source, Lean, exact arithmetic, export and independent kernel audit."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
from tools.substitute import swap

ROOT = Path(__file__).resolve().parent
LEAN = '6caaee842e9495688c1567e78c0e68dbb96942aa'
MATHLIB = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'
TRUST = ['propext', 'Classical.choice', 'Quot.sound']
WINDOWS_NANODA = 'de57d9dd7f647eb57398bc3dab4dcaa1d64f961f3f49964d5455fbddc73b35a8'
PUBLIC = 'ParityNoise.'
NEGATIVES = [
    'open_rectangle',
    'sharp_strips',
    'shared_parity_lower',
    'ideal_simulation',
    'Five.sharp_fifth',
    'Fixed.fixed_step',
    'Fixed.reliable_compiler',
    'Fixed.sharp_deterministic_count',
    'fan_two_reliable',
    'logarithmic_sharing'
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def save(file, d):
    file.write_bytes((json.dumps(d, indent=2, sort_keys=True, ensure_ascii=False) + '\n').encode())


def txt(file):
    return file.read_text('utf-8', errors='replace')


def manifest(root):
    out = {}
    for line in txt(root / 'SHA256SUMS').splitlines():
        item = re.fullmatch(r'([a-f0-9]{64})  ([.a-zA-Z0-9_/-]+)', line)
        require(item, 'bad checksum record')
        digest, name = item.groups()
        p = root / name
        require(not p.is_symlink() and p.resolve().is_relative_to(root) and
                name not in out and p.is_file() and sha(p) == digest,
                'missing or changed: ' + name)
        out[name] = digest
    actual = {p.relative_to(root).as_posix() for p in root.rglob('*.lean')
              if not any(s in {'.git', '.lake', '.audit'} for s in p.relative_to(root).parts)}
    require(actual == {p for p in out if p.endswith('.lean')}, 'unlisted Lean source')
    return out


def exe(name):
    if isinstance(name, Path) and os.name == 'nt' and not name.suffix:
        name = name.with_suffix('.exe')
    p = shutil.which(str(name))
    require(p, f'{name} missing. See README for dependencies.')
    return Path(p).absolute()


def command(args, cwd, env, output, expect=True, errfile=None):
    with output.open('wb') as out:
        if errfile:
            with errfile.open('wb') as err:
                rc = sp.call(list(map(str, args)), cwd=cwd, env=env, stdout=out, stderr=err)
        else:
            rc = sp.call(list(map(str, args)), cwd=cwd, env=env, stdout=out, stderr=sp.STDOUT)
    if expect and rc:
        print(txt(errfile or output)[-1800:], file=sys.stderr)
        raise RuntimeError(f'{args[0]} exited {rc}, see {errfile or output}')
    return rc


def pins(project, lib, deps, git, env):
    pins = {e['name']: e['rev'] for e in json.loads((project / 'lake-manifest.json').read_bytes())['packages']}
    require(pins.get('mathlib') == MATHLIB and len(pins) == 9, 'unexpected dependency lock')
    for name, rev in pins.items():
        p = lib if name == 'mathlib' else deps / name
        require((p / '.git').exists(), 'git checkout required: ' + str(p))
        flags = [git, '--no-optional-locks', '-C', p]
        if os.name == 'nt':
            flags[2:2] = ['-c', 'safe.directory=' + p.resolve().as_posix()]
        recorded = sp.check_output([*flags, 'rev-parse', 'HEAD'], env=env).decode().strip()
        require(recorded == rev, 'wrong revision for ' + name)
        require(not sp.check_output([*flags, 'status', '--porcelain', '-uno'], env=env),
                'local changes to tracked sources for ' + name)
    return pins


def plan(project):
    modules = {'ParityNoise': project / 'ParityNoise.lean'}
    for p in sorted((project / 'ParityNoise').rglob('*.lean')):
        modules['.'.join(p.relative_to(project).with_suffix('').parts)] = p
    order = []
    seen = set()
    def visit(name):
        if name in order:
            return
        require(name in modules and name not in seen, 'missing or cyclic import: ' + name)
        seen.add(name)
        s = txt(modules[name])
        require(not re.search(r'\b(sorry|admit|native_decide|ofReduceBool|ofReduceNat|axiom|unsafe|extern|run_tac|implemented_by)\b', s), 'unapproved term: ' + name)
        for dep in re.findall(r'^import (\S+)\s*$', s, re.M):
            if not dep.startswith('Mathlib.'):
                visit(dep)
        order.append(name)
    visit('ParityNoise')
    require(set(order) == set(modules), 'unreachable source')
    statements = re.findall(r'^#print axioms (\S+)', txt(modules['ParityNoise']), re.M)
    checks = re.findall(r'^#check (\S+)', txt(modules['ParityNoise']), re.M)
    count = sum(len(re.findall(r'^theorem ', txt(p), re.M)) for p in modules.values())
    require(checks == statements and count == len(set(statements)) == len(statements)
            and set(map(lambda n: PUBLIC + n, NEGATIVES)) <= set(statements), 'audit coverage')
    return modules, order, statements


def compile_proof(project, run, lean, env, modules, order, statements):
    objects = run / 'objects'
    hashes = {}
    for i, name in enumerate(order, 1):
        print(f'Lean {i}/{len(order)}  {name}', flush=True)
        src = modules[name].relative_to(project)
        obj = objects / src.with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True, parents=True)
        log = run / (name + '.log')
        command([lean, '-j', '1', '-s', '65536', '-o', obj, src], project, env, log)
        require('warning:' not in txt(log) and 'error:' not in txt(log), 'diagnostic in ' + name)
        hashes[name] = sha(obj)
    save(run / 'objects.json', hashes)
    audit = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", txt(log), re.M))
    require(set(audit) == set(statements), 'names missing from axiom audit')
    for name, used in audit.items():
        require(set(used.split(', ')) <= set(TRUST), 'unapproved axiom in ' + name)
    save(run / 'axioms.json', audit)
    return len(audit)


def failed_lean(project, run, lean, env):
    src = txt(project / 'ParityNoise' / 'Fifth' / 'SharpFifth.lean')
    lead, body = src.split('theorem sharp_fifth ')
    statement, proof = body.split(' := by\n', 1)
    suffix = proof[proof.index('\nend ParityNoise.Five'):]
    name = 'WrongProof.lean'
    (project / name).write_bytes((lead + 'theorem sharp_fifth ' + statement +
                                  ' := by\n  exact True.intro\n' + suffix).encode())
    log = run / 'lean-mutation.log'
    rc = command([lean, '-j', '1', '-s', '65536', name], project, env, log, False)
    msg = txt(log)
    require(rc != 0 and 'True.intro' in msg and 'type mismatch' in msg.lower()
            and 'Reliable' in msg and 'unknown' not in msg.lower(),
            'Lean did not report the intended proof mismatch')
    (project / name).unlink()


def inspect_stream(file, statements):
    names = {0: ''}
    axioms, targets = set(), set()
    with file.open('rb') as stream:
        meta = json.loads(next(stream))['meta']
        require(meta['lean'] == {'version': '4.19.0', 'githash': LEAN}, 'wrong export metadata')
        for line in stream:
            if b'"in":' in line:
                d = json.loads(line)
                e = d.get('str', d.get('num'))
                if e is not None:
                    prefix = names[e['pre']]
                    names[d['in']] = (prefix + '.' if prefix else '') + str(e.get('str', e.get('i')))
            if line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)['axiom']['name']])
            if line.startswith(b'{"thm":'):
                entry = json.loads(line)['thm']
                name = names[entry['name']]
                if name in statements:
                    require(isinstance(entry['value'], int) and name not in targets,
                            'missing or duplicate proof: ' + name)
                    targets.add(name)
    require(axioms == set(TRUST), 'unexpected axiom set in stream: ' + str(axioms))
    require(targets == set(statements), 'absent from export: ' + str(set(statements) - targets))


def export(project, run, lake, env, buildenv, order, statements):
    tools = project / 'tools' / 'export'
    command([lake, 'build', 'emitproof'], tools, buildenv, run / 'build-exporter.log')
    binary = exe(tools / '.lake' / 'build' / 'bin' / ('emitproof.exe' if os.name == 'nt' else 'emitproof'))
    data, log = run / 'proof.ndjson', run / 'export.log'
    command([binary, *order[:-1]], project, env, data, errfile=log)
    lines = txt(log)
    mods = dict(re.findall(r'^MODULE (\S+) (\d+)$', lines, re.M))
    require(set(mods) == set(order[:-1]), 'exporter did not cover all modules')
    roots = int(re.search(r'^ROOTS (\d+)$', lines, re.M)[1])
    total = int(re.search(r'^EXPORTED (\d+)$', lines, re.M)[1])
    require(roots == sum(map(int, mods.values())) and total >= roots, 'root accounting')
    skips = [l for l in lines.splitlines() if l.startswith('NONLOGICAL ')]
    for s in skips:
        require(re.search(r'\.(_cstage\d+|_unsafe_rec|_spec_\d+|_elambda_\d+)$', s.split()[2]),
                'unexpected compiler helper: ' + s)
    inspect_stream(data, set(statements))
    return data, dict(roots=roots, declarations=total, compiler_helpers=len(skips),
                      stream_bytes=data.stat().st_size, stream_sha256=sha(data))


def nanoda(checker, run, data, env, total):
    def invoke(src, label, positive):
        config = run / 'nanoda.json'
        save(config, dict(export_file_path=src.name, use_stdin=False,
                          permitted_axioms=TRUST, unpermitted_axiom_hard_error=True,
                          nat_extension=True, string_extension=True,
                          print_success_message=True, pp_to_stdout=True))
        log = run / (label + '.log')
        rc = command([checker, config], run, env, log, expect=positive)
        msg = txt(log)
        if positive:
            require(f'Checked {total} declarations with no errors' in msg, 'unclear Nanoda result')
        else:
            require(rc != 0 and 'assertion failed: self.def_eq(u, v)' in msg,
                    'expected a definitional equality failure in ' + label)
        return rc

    print('Checking the complete declaration stream with Nanoda', flush=True)
    invoke(data, 'accepted', True)
    mutants = []
    for theorem in NEGATIVES:
        print('Testing wrong proof of ' + theorem, flush=True)
        dest = run / 'substitution.ndjson'
        item = swap(data, dest, PUBLIC + theorem, PUBLIC + 'sq_seven')
        item.update(sha256=sha(dest), rc=invoke(dest, 'reject-' + theorem, False))
        mutants.append(item)
        dest.unlink()
    save(run / 'mutations.json', mutants)
    return len(mutants)


def args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', type=Path, help='directory with lean and lake 4.19.0')
    parser.add_argument('--nanoda', default=os.environ.get('NANODA', 'nanoda_bin'),
                        help='Nanoda executable from the Lean 4.35.0 distribution')
    parser.add_argument('--mathlib', type=Path, help='pinned prebuilt mathlib checkout (offline)')
    parser.add_argument('--deps', type=Path, help='packages directory if separate from mathlib')
    parser.add_argument('--out', type=Path, help='new, empty directory to retain logs, objects and export')
    return parser.parse_args()


def run_all(opt, run):
    require(sys.version_info >= (3, 11), 'Python 3.11 or later required')
    items = manifest(ROOT)
    project = run / 'source'
    for f in [*items, 'SHA256SUMS']:
        target = project / f
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f, target)
    require(manifest(project) == items, 'copy mismatch')
    modules, order, statements = plan(project)
    lean = exe(opt.lean_bin / 'lean' if opt.lean_bin else 'lean')
    lake = exe(opt.lean_bin / 'lake' if opt.lean_bin else 'lake')
    checker = exe(opt.nanoda)
    git = exe('git')
    if os.name == 'nt':
        require(sha(checker) == WINDOWS_NANODA, 'expected pinned Windows Nanoda binary')
    env = dict(os.environ, LEAN_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', PYTHONUTF8='1')
    for k in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'PYTHONPATH', 'LEAN_OPTS', 'LEAN_ABORT_ON_PANIC']:
        env.pop(k, None)
    env['PATH'] = str(lean.parent) + os.pathsep + env['PATH']
    version = sp.check_output([lean, '--version'], cwd=project, env=env).decode()
    require('4.19.0,' in version and LEAN[:12] in version, 'wrong Lean: ' + version)
    save(run / 'tools.json', {k: sha(p) for k, p in [('lean', lean), ('lake', lake),
          ('nanoda', checker), ('python', Path(sys.executable)), ('git', git)]})
    if not opt.mathlib:
        require(opt.deps is None, '--deps requires --mathlib')
        print('Fetching pinned packages and cache in the isolated copy', flush=True)
        imports = sorted({imp for p in modules.values() for imp in
                          re.findall(r'^import (Mathlib\.\S+)', txt(p), re.M)})
        env['MATHLIB_NO_CACHE_ON_UPDATE'] = '1'
        command([lake, 'exe', 'cache', 'get', *imports], project, env, run / 'cache.log')
        deps = project / '.lake' / 'packages'
        lib = deps / 'mathlib'
    else:
        lib = opt.mathlib.resolve()
        deps = opt.deps.resolve() if opt.deps else lib / '.lake' / 'packages'
    locked = pins(project, lib, deps, git, env)
    require(manifest(project) == items, 'bootstrap modified package files')
    paths = [lib, *[deps / n for n in locked if n != 'mathlib']]
    paths = [p / '.lake' / 'build' / 'lib' / 'lean' for p in paths]
    require((paths[0] / 'Mathlib').is_dir(), 'missing compiled mathlib')
    lenv = dict(env, LEAN_PATH=os.pathsep.join(map(str, [run / 'objects', *paths])))
    command([sys.executable, '-I', '-B', 'tools/exact.py'], project, env, run / 'exact.json')
    exact = json.loads((run / 'exact.json').read_bytes())
    print('Exact arithmetic passed', flush=True)
    audits = compile_proof(project, run, lean, lenv, modules, order, statements)
    failed_lean(project, run, lean, lenv)
    print('Exporting every safe, total declaration', flush=True)
    data, summary = export(project, run, lake, lenv, env, order, statements)
    wrong = nanoda(checker, run, data, env, summary['declarations'])
    require(manifest(project) == items == manifest(ROOT), 'final integrity check failed')
    summary.update(proof_modules=len(order)-1, axiom_reports=audits,
                   nanoda_wrong_proofs_rejected=wrong, lean_wrong_proofs_rejected=1,
                   exact=exact, dependency_pins=locked, package_manifest=sha(ROOT / 'SHA256SUMS'))
    save(run / 'receipt.json', summary)
    print(f"PASS  {audits} axiom reports, {summary['declarations']} checked declarations, "
          f"{wrong} Nanoda rejections and a Lean rejection", flush=True)


if __name__ == '__main__':
    opt = args()
    if opt.out:
        target = opt.out.resolve()
        require(not target.is_relative_to(ROOT), 'choose a new directory outside this package')
        target.mkdir(exist_ok=True, parents=True)
        require(not any(target.iterdir()), 'output must be empty')
        run_all(opt, target)
    else:
        with tempfile.TemporaryDirectory(prefix='noise-') as out:
            run_all(opt, Path(out).resolve())
