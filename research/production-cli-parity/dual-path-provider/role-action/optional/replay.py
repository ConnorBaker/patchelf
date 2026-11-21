"""Replay from the complete, verified 0834265e 210-module compiled parent. No native editor build."""
import argparse,gzip,json,hashlib,os,shutil,subprocess,sys,tempfile,runpy
from pathlib import Path
here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
for arg in ['parent','repo','sdk-bin']:ap.add_argument('--'+arg,required=True,type=Path)
ap.add_argument('--verified',type=Path,help='Check an independently compiled complete candidate tier instead of rebuilding its reverse.')
ap.add_argument('--ffi',type=Path,help='Optional matched readArgumentFile VM wrapper for raw response-file Main controls.')
a=ap.parse_args();base=a.parent.resolve();sdk=a.sdk_bin.resolve();repo=a.repo.resolve()
pin='12b5c9f244ecdf4187c5cdf20094d15729e4d958'
prefix='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/'
def git(spec):return subprocess.check_output(['git','-C',repo,'show',spec])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='optional-role-') as td:
 d=Path(td);w=a.verified.resolve() if a.verified else d/'new'
 env=dict(os.environ,SDK_BIN=str(sdk),LEAN_PATH=f'{d}:{w}',PATH=str(sdk)+':'+os.environ['PATH'])
 def run(cmd):return subprocess.check_output(cmd,cwd=d,env=env)
 (d/'version').write_bytes(git(pin+':version'))
 (d/'bindings.json.gz').write_bytes(git('11818edcc:'+prefix+'bindings.json.gz'))
 before=json.loads(gzip.decompress((d/'bindings.json.gz').read_bytes()))
 after=json.loads(gzip.decompress((here/'selected.json.gz').read_bytes()))
 if not a.verified:w.mkdir()
 for n,b in before.items():
  p=Path(*n.split('.')); f=(base/p).with_suffix('.lean')
  for ext,h in {'.lean':b['source'],'.olean':b['artifact'],**b['facets']}.items():
   origin=f.with_suffix(ext);assert sha(origin)==h,(n,ext)
   if a.verified:continue
   dest=(w/p).with_suffix(ext);dest.parent.mkdir(parents=True,exist_ok=True)
   if ext=='.lean' and after[n]['source']!=b['source']:
    if n=='OrderedMeaning':
     dest.write_bytes(origin.read_bytes().replace(b'simp [PathRoleValue.request,',b'simp [PathRoleValue.request,PathRoleValue.setPath,'))
    else:dest.write_bytes(git(pin+':lean/'+str(p.with_suffix('.lean'))))
   else:
    try:os.link(origin.resolve(),dest)
    except OSError:shutil.copyfile(origin,dest)
 if not a.verified:
  (d/'base').symlink_to(base)
  run([sys.executable,here/'reverse.py'])
 checked=run([sys.executable,here/'check.py',w,sdk,repo,pin,d/'bindings.json.gz'])
 assert json.loads(checked)==after
 for n in ['Patchelf','Patchelf.Elf.PathRoleRequest','GroupedConstruction','Standalone']:run([sdk/'leanchecker',n])
 for n in ['Parametric','LegacyClient','Instances','Axioms','Control']:
  shutil.copyfile(here/(n+'.lean'),d/(n+'.lean'))
 run([sdk/'lean','-DwarningAsError=true','-o','Parametric.olean','Parametric.lean'])
 assert sha(d/'Parametric.olean')==(here/'parametric.sha256').read_text().strip()
 run([sdk/'leanchecker','Parametric'])
 run([sdk/'lean','-DwarningAsError=true','LegacyClient.lean'])
 run([sdk/'lean','Instances.lean'])
 assert run([sdk/'lean','Axioms.lean'])==(here/'theorem.log').read_bytes()
 (d/'provider.py').write_bytes(git('317c7a1e7:research/production-cli-parity/dual-path-provider/replay.py'))
 runpy.run_path(str(here/'guests.py'))['guests'](d,d/'provider.py')
 assert run([sdk/'lean','--run','Control.lean'])==(here/'control.log').read_bytes()
 rows=json.loads(run([sys.executable,here/'process.py',base,w,sdk,*([a.ffi.resolve()] if a.ffi else [])]))
 if not a.ffi: assert rows==json.loads((here/'process-literal.json').read_bytes())
 run([sys.executable,here/'public-controls.py',d,w,sdk,repo])
 print('210 source/facet sets and actual project imports, five kernels, 40 source goals,',len(rows),'matched process outcomes and predecessor public controls passed.')
