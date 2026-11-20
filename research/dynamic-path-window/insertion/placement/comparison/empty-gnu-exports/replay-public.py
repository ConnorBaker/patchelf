"""Two fresh leaves on the explicitly selected settled public parent.
Fixtures are the original swapped-PLT portable/{now,lazy}/source and lib files.
This runner does not rebuild or certify all artifacts merely available in parent.
"""
import argparse, hashlib, json, os, pathlib, re, subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ['lake', 'mathlib', 'imports', 'fixtures', 'out']:
    p.add_argument('--' + key, type=pathlib.Path, required=True)
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
a.out.mkdir(parents=True, exist_ok=False)
imp = a.out / 'imports'
imp.mkdir()
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
env = {k: os.environ[k] for k in ['HOME', 'PATH'] if k in os.environ}
env['LEAN_PATH'] = str(imp.resolve())
parent = json.loads((here / 'public-parent-artifacts.json').read_text())
for name, expected in parent.items():
    f = a.imports / name
    assert sha(f) == expected, name
    (imp / f.name).symlink_to(f.resolve())

def lean(args, timeout=180):
    return subprocess.run([str(a.lake.resolve()), 'env', 'lean',
                           '-DmaxHeartbeats=200000', *map(str, args)],
                          cwd=a.mathlib, env=env, capture_output=True,
                          text=True, timeout=timeout)

builds = []
for name in ['EmptyGNUUseful', 'OrdinaryEmptyGNUWatchMain']:
    src = here / 'sources' / (name + '.lean')
    dst = imp / (name + '.olean')
    r = lean(['-R', src.parent, '-o', dst, src])
    (a.out / (name + '.log')).write_text(r.stdout + r.stderr)
    assert r.returncode == 0 and 'warning:' not in r.stdout + r.stderr
    audit = a.out / (name + 'Audit.lean')
    audit.write_text('import Lean\nimport ' + name + '''
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `''' + name + ''' | throwError "missing module"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"ROOT_OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
''')
    ar = lean([audit])
    log = ar.stdout + ar.stderr
    (a.out / (name + '-audit.log')).write_text(log)
    axioms = {v.strip() for group in re.findall(r'depends on axioms: \[([^]]*)\]', log)
              for v in group.split(',')}
    assert ar.returncode == 0 and 'warning:' not in log
    assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}
    builds.append(dict(module=name, source_sha256=sha(src),
                       artifact_sha256=sha(dst), owned=log.count('ROOT_OWNED ')))

pins = {'now': '1e4aa55f66d8df5e95a192e303f9ece7f045964c91cac6b36e5f775041c3f24b',
        'lazy': 'b1cce7492eb792a947b1c47dee8b951e225dab9a8ac7a6d59ff705b3428be95e'}
expected = json.loads((here / 'public-controls.json').read_text())
rows = []
for old in expected:
    mode, action, role = old['mode'], old['action'], old['role']
    base = a.fixtures / mode
    src, target = base / 'source', a.out / (mode + '-' + action + '-' + role + '.elf')
    assert sha(src) == pins[mode]
    r = lean(['--run', here / 'sources/OrdinaryEmptyGNUWatchMain.lean',
              action, role, src, '$ORIGIN/lib', target])
    row = dict(mode=mode, action=action, role=role, source_sha256=sha(src),
               exit=r.returncode, stdout=r.stdout, stderr=r.stderr,
               target_sha256=sha(target) if target.exists() else None,
               source_unchanged=sha(src) == pins[mode])
    if action == 'set':
        target.chmod(0o755)
        nr = subprocess.run([str(target.resolve())], capture_output=True, text=True,
                            env=dict(env, LD_LIBRARY_PATH=str((base / 'lib').resolve())), timeout=10)
        row['native'] = dict(exit=nr.returncode, stdout=nr.stdout, stderr=nr.stderr)
    assert row == old, (row, old)
    rows.append(row)
    (a.out / 'report.json').write_text(json.dumps(dict(builds=builds, cases=rows), indent=2) + '\n')
    print(mode, action, role, row['exit'], flush=True)
