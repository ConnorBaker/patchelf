"""Rebuild the five final low-reader leaves on authenticated unchanged ancestors.
Run old/new GNU observations, real native fixtures and bounded malformed controls.
The whole public source-reverse/caller is verified in the separate integration packet.
"""
import argparse, hashlib, json, os, pathlib, re, subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ['lake', 'mathlib', 'old-imports', 'original-source', 'libz', 'ordinary', 'provider-lib', 'out']:
    p.add_argument('--'+key, type=pathlib.Path, required=True)
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
repo = next(d for d in here.parents if (d/'.git').exists())
a.out.mkdir(parents=True, exist_ok=False)
oldimp, newimp = a.out/'old-imports', a.out/'new-imports'
oldimp.mkdir(); newimp.mkdir()
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
env = {k: os.environ[k] for k in ['HOME', 'PATH'] if k in os.environ}
for name, expected in json.loads((here/'old-artifacts.json').read_text()).items():
    f = a.old_imports/(name+'.olean')
    assert sha(f) == expected, name
    (oldimp/f.name).symlink_to(f.resolve())
for name in json.loads((here/'new-parent-artifacts.json').read_text()):
    (newimp/(name+'.olean')).symlink_to((oldimp/(name+'.olean')).resolve())

def lean(imp, args, timeout=120):
    return subprocess.run([str(a.lake.resolve()), 'env', 'lean', '-DmaxHeartbeats=200000', *map(str,args)],
                          cwd=a.mathlib, env=dict(env, LEAN_PATH=str(imp.resolve())),
                          capture_output=True, text=True, timeout=timeout)

sources = {'SelectedHash': here/'sources/SelectedHash.lean',
           'GNURoleQuery': repo/'research/dynamic-path-window/insertion/GNURoleQuery.lean',
           'EmptyGNUUseful': here.parent/'empty-gnu-exports/sources/EmptyGNUUseful.lean',
           'GNUEmptyAcquisition': here/'sources/GNUEmptyAcquisition.lean',
           'GNUEmptyMain': here/'sources/GNUEmptyMain.lean'}
pins = json.loads((here/'final-source-pins.json').read_text())
builds = []
for name, src in sources.items():
    assert sha(src) == pins[name], name
    r = lean(newimp, ['-R',src.parent,'-o',newimp/(name+'.olean'),src])
    (a.out/(name+'.log')).write_text(r.stdout+r.stderr)
    assert r.returncode == 0 and 'warning:' not in r.stdout+r.stderr, name
    audit = a.out/(name+'Audit.lean')
    audit.write_text('import Lean\nimport '+name+'''
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `'''+name+''' | throwError "missing module"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"ROOT_OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
''')
    ar = lean(newimp,[audit]); log = ar.stdout+ar.stderr
    (a.out/(name+'-audit.log')).write_text(log)
    axioms = {v.strip() for group in re.findall(r'depends on axioms: \[([^]]*)\]',log)
              for v in group.split(',')}
    assert ar.returncode == 0 and 'warning:' not in log
    assert axioms <= {'propext','Classical.choice','Quot.sound'}
    builds.append(dict(module=name,source_sha256=sha(src),artifact_sha256=sha(newimp/(name+'.olean')),
                       owned=log.count('ROOT_OWNED '),axioms=sorted(axioms)))
    print('built',name,builds[-1]['owned'],flush=True)

fixtures = a.out/'fixtures'
gr = subprocess.run(['python3',str(here/'make-fixtures.py'),'--source',str(a.original_source),
                     '--out',str(fixtures)],capture_output=True,text=True)
assert gr.returncode == 0, gr.stderr
expected_fixtures = json.loads((here/'fixtures.json').read_text())
assert json.loads((fixtures/'fixtures.json').read_text()) == expected_fixtures
inputs = {r['case']:fixtures/(r['case']+'.elf') for r in expected_fixtures}
inputs.update({'canonical-libz':a.libz,'ordinary-no-spare':a.ordinary})
expected_old = [r for r in json.loads((here/'acquisition-controls.json').read_text()) if r['mode']=='old']
expected_new = json.loads((here/'early-controls.json').read_text())
rows = []
for mode,imp,expected in [('old',oldimp,expected_old),('early',newimp,expected_new)]:
    for before in expected:
        f = inputs[before['case']]
        assert sha(f) == before['source_sha256']
        r = lean(imp,['--run',sources['GNUEmptyMain'],f])
        row = dict(mode=mode,case=before['case'],source_sha256=sha(f),exit=r.returncode,
                   stdout=r.stdout,stderr=r.stderr)
        assert row == before, (row,before)
        rows.append(row)
        print(mode,row['case'],row['exit'],flush=True)
native = []
for before in json.loads((here/'native-sources.json').read_text()):
    f = inputs[before['case']]; f.chmod(0o755)
    r = subprocess.run([str(f.resolve())],capture_output=True,text=True,
                       env=dict(env,LD_LIBRARY_PATH=str(a.provider_lib.resolve())),timeout=10)
    row = dict(case=before['case'],source_sha256=sha(f),exit=r.returncode,stdout=r.stdout,stderr=r.stderr)
    assert row == before, (row,before)
    native.append(row)

padded = a.out/'padded'
pr = subprocess.run(['python3',str(here/'make-padded.py'),'--source',str(inputs['boundary']),
                     '--out',str(padded)],capture_output=True,text=True)
assert pr.returncode == 0, pr.stderr
assert json.loads((padded/'fixtures.json').read_text()) == json.loads((here/'padded-fixtures.json').read_text())
measurements = []
for imp,mode in [(oldimp,'old'),(newimp,'early')]:
    for f in sorted(padded.glob('*.elf')):
        r = lean(imp,['--run',here/'BenchmarkGNU.lean',f])
        assert r.returncode == 0, r.stderr
        measurements.append(dict(mode=mode,case=f.stem,source_sha256=sha(f),stdout=r.stdout,stderr=r.stderr))
        print('padded',mode,f.stem,flush=True)
for case in {r['case'] for r in measurements}:
    both = [r for r in measurements if r['case']==case]
    assert both[0]['stdout'].splitlines()[0] == both[1]['stdout'].splitlines()[0]
(a.out/'report.json').write_text(json.dumps(dict(builds=builds,cases=rows,native=native,padded=measurements),indent=2)+'\n')
