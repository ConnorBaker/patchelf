from pathlib import Path
import gzip,json,hashlib,re,os,subprocess,concurrent.futures
D=Path(__file__).parent;B=Path('/tmp/patchelf-literal-mode-608-regjw_gt');C=json.loads(gzip.decompress((B/'sources.json.gz').read_bytes()));S=Path('/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64');F=['.olean','.olean.private','.olean.server','.ir'];H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();R=lambda n:Path(*n.split('.'));research={n:r for n,r in C.items()if r['category']=='research'};research.update({n:{} for n in ['SameSlot','SameSlotSource']});C.update({n:{} for n in ['SameSlot','SameSlotSource']});imports={n:set(re.findall(r'(?m)^(?:public )?import ([\w.]+)',(D/'source'/R(n)).with_suffix('.lean').read_text()))for n in research};changed={n for n in research if H((D/'source'/R(n)).with_suffix('.lean'))!=C[n].get('sourceSha')};affected=set(json.loads((D/'affected.json').read_text()))-{'Patchelf.CLI.Flags'}
print('changed',sorted(changed),'affected',len(affected),flush=True);(D/'affected.json').write_text(json.dumps(sorted(affected),indent=2));done=set(C)-affected;blocked=set();env=dict(os.environ,LEAN_PATH=str(D/'lib'),PATH=str(S/'bin')+':'+os.environ['PATH'])
# Remove every output first, including symlinks into the immutable parent.
for n in ([] if os.environ.get("RESUME") else affected):
 for ext in F:
  p=Path(str(D/'lib'/R(n))+ext)
  if p.exists()or p.is_symlink():p.unlink()
def build(n):
 f=(D/'source'/R(n)).with_suffix('.lean');t=(D/'lib'/R(n)).with_suffix('.olean')
 if os.environ.get('RESUME') and t.exists() and t.stat().st_mtime>=f.stat().st_mtime and all(t.stat().st_mtime >= (D/'lib'/R(d)).with_suffix('.olean').stat().st_mtime for d in imports[n]):return n,0
 deps={}
 for line in subprocess.check_output([S/'bin/lean','--deps',f],cwd=D/'source',env=env,text=True).splitlines():
  q=Path(line);root=q.with_suffix('');deps[str(q)]={ext:H(Path(str(root)+ext)) for ext in F if Path(str(root)+ext).exists()}
 (D/'logs'/(n+'.bindings.json')).write_text(json.dumps(deps,sort_keys=True))
 r=subprocess.run([S/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=1600000','--root='+str(D/'source'),'-o',t,f],cwd=D/'source',env=env,text=True,capture_output=True);(D/'logs'/n).write_text(r.stdout+r.stderr);print(n,r.returncode,flush=True);return n,r.returncode
while set(C)-done-blocked:
 group=sorted(n for n in affected if n not in done|blocked and imports[n]<=done|{'Init','Lean','Std'} )
 if not group:break
 with concurrent.futures.ThreadPoolExecutor(3)as ex:
  for n,rc in ex.map(build,group):(done if rc==0 else blocked).add(n)
print('blocked',sorted(blocked),'remaining',sorted(set(C)-done),flush=True)
