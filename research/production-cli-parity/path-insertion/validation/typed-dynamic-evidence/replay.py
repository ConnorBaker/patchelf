#!/usr/bin/env python3
"""Replay on a consistent production 4.29.1 parent plus NativeWord/SourceStage."""
import argparse, os, pathlib, re, subprocess
p = argparse.ArgumentParser()
p.add_argument('--lean', required=True)
p.add_argument('--imports', required=True, help='Colon-separated consistent parent import directories')
p.add_argument('--out', required=True)
a = p.parse_args()
evidence = pathlib.Path(__file__).resolve().parent
source = evidence.parent
out = pathlib.Path(a.out).resolve()
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_PATH=str(out) + ':' + a.imports)
for name in ['TypedDynamic', 'NativeWord64', 'TypedDynamicStage']:
    run = subprocess.run([a.lean, '-DwarningAsError=true', '-DmaxHeartbeats=200000',
                          '-o', str(out / (name + '.olean')), name + '.lean'],
                         cwd=source, env=env, text=True, capture_output=True)
    (out / (name + '.log')).write_text(run.stdout + run.stderr)
    run.check_returncode()
for name in ['AuditTypedDynamic', 'ResidualControl']:
    run = subprocess.run([a.lean, '-DwarningAsError=true', '-DmaxHeartbeats=200000',
                          'typed-dynamic-evidence/' + name + '.lean'],
                         cwd=source, env=env, text=True, capture_output=True)
    text = run.stdout + run.stderr
    (out / (name + '.log')).write_text(text)
    run.check_returncode()
    if name == 'AuditTypedDynamic':
        axioms = {v.strip() for group in re.findall(r'depends on axioms: \[(.*?)\]', text)
                  for v in group.split(',')}
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, axioms
    else:
        assert text.splitlines() == ['#[(1, 0), (0, 11)]', '#[(1, 0), (29, 7), (0, 22)]'], text
print('Three modules, owned-declaration audit and residual control PASS')
