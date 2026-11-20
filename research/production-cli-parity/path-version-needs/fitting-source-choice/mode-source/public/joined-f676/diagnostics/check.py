from pathlib import Path
import os,json,subprocess,hashlib
D=Path(__file__).parent;S=Path('/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin');e=os.environ.copy();e['LEAN_PATH']=str(D/'lib');e['PATH']=str(S)+':'+e['PATH'];out=D/'literal';out.mkdir(exist_ok=True);files=json.loads((D/'fixtures.json').read_text())
r=subprocess.run([S/'lean','--run',D/'JoinedCases.lean',out,*files],env=e,cwd=D/'source',capture_output=True,text=True);(D/'literal.json').write_text(json.dumps({'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr},indent=2));print(r.returncode,r.stdout,r.stderr,flush=True)
rows=[]
for f in sorted(out.glob('*')):
 native=D/'native'/f.name;rows.append({'file':f.name,'sha':hashlib.sha256(f.read_bytes()).hexdigest(),'nativeSame':native.read_bytes()==f.read_bytes()});assert rows[-1]['nativeSame'],f
(D/'literal-native.json').write_text(json.dumps(rows,indent=2));print('certificates',len(rows),flush=True)
for n in ['ModePublication','RawMode']:
 r=subprocess.run([S/'leanchecker',n],env=e,cwd=D/'source',capture_output=True,text=True);(D/(n+'-kernel.json')).write_text(json.dumps({'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr},indent=2));print('kernel',n,r.returncode,flush=True)
