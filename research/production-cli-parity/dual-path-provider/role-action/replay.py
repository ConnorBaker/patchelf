"""Usage: python3 replay.py TIER SDK_BIN RESEARCH_REPO."""
import gzip, json, os, runpy, shutil, subprocess, sys, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent
tier, sdk, repo = (Path(p).resolve() for p in sys.argv[1:])
env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}")
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    env['LEAN_PATH'] = f"{d}:{tier}"
    def run(*args):
        return subprocess.check_output(args,cwd=d,env=env,text=True)
    for name in ['Goal64','Collision','SourceCases','Axioms']:
        shutil.copyfile(here/(name+'.lean'),d/(name+'.lean'))
    recipe = run('git','-C',repo,'show','317c7a1e76f5de453b4603a78d2789fbcf2765fa:research/production-cli-parity/dual-path-provider/replay.py')
    (d/'provider.py').write_text(recipe)
    provider = runpy.run_path(str(d/'provider.py'))
    source,_ = provider['build_package'](d)
    for a,b in [(15,29),(29,15)]:
        (d/f'{a}-{b}.so').write_bytes(provider['install_both'](source.read_bytes(),a,b))
    run(sdk/'lean','-DwarningAsError=true','-o','Goal64.olean','Goal64.lean')
    run(sdk/'leanchecker','Goal64')
    assert run(sdk/'lean','Axioms.lean') == (here/'compile.log').read_text()
    assert ''.join(run(sdk/'lean','--run',n+'.lean') for n in ['Collision','SourceCases']) == (here/'cases.log').read_text()
    assert json.loads(run(sys.executable,here/'ledger.py',tier,sdk)) == json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
    print('Verified singletonGoal, the typed projection collision, 24 source-goal comparisons and 95 actual import-bound modules.')
