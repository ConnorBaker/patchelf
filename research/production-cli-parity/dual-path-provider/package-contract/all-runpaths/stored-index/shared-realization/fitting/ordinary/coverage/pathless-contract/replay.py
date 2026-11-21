"""Rebuild 11 pinned product modules and check the source proof and six loader files."""
import argparse, gzip, hashlib, json, os, shutil, subprocess as sp, tempfile
from graphlib import TopologicalSorter
from pathlib import Path
from cases import ORIGINAL, BASH, cases

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
ap.add_argument('--loader',type=Path,default=ORIGINAL)
ap.add_argument('--bash',type=Path,default=BASH)
ap.add_argument('--report',type=Path)
a=ap.parse_args()
sdk=a.sdk.resolve()
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
proof=json.loads((here/'bindings.json').read_text())
with tempfile.TemporaryDirectory(prefix='glibc-bootstrap-path-') as tmp:
    d=Path(tmp); env=os.environ|{'LEAN_PATH':str(d),'PATH':str(sdk)+':'+os.environ['PATH']}
    record={}
    for n in TopologicalSorter({n:r['deps'] for n,r in proof['modules'].items()}).static_order():
        r=proof['modules'][n];rel=Path(*n.split('.')).with_suffix('.lean')
        f=d/rel;f.parent.mkdir(exist_ok=True,parents=True)
        if n.startswith('Patchelf.'):
            f.write_bytes(sp.check_output(['git','-C',here,'show',proof['source']+':lean/'+str(rel)]))
        else:
            shutil.copyfile(here/rel,f)
        assert digest(f)==r['source'],n
        sp.run([sdk/'lean','--root='+str(d),'-DwarningAsError=true','-o',f.with_suffix('.olean'),f],env=env,cwd=d,check=True)
        deps=sp.check_output([sdk/'lean','--deps',f],text=True,env=env,cwd=d).splitlines()
        project={'.'.join(p.relative_to(d).with_suffix('').parts):digest(p) for p in map(Path,deps) if p.is_relative_to(d)}
        assert set(project)==set(r['deps']) and all(h==record[k] for k,h in project.items()),n
        record[n]=digest(f.with_suffix('.olean'))
    for n in ['BootstrapPath','ObserveBootstrap']:
        sp.run([sdk/'leanchecker',n],cwd=d,env=env,check=True)
    results=cases(d,env,a.loader.resolve(),a.bash.resolve())
    if a.report:
        a.report.write_text(json.dumps({'cold_olean':record,'cases':results},indent=2)+'\n')
    elif results!=json.loads((here/'results.json').read_text())['cases']:
        raise SystemExit('native outcomes differ from recorded six cases')
    print('PASS',len(record),'source modules, both kernels, six double-reader and twelve native runs')
