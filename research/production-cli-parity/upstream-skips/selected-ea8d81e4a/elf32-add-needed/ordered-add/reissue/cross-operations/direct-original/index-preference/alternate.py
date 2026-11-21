from pathlib import Path
import os,subprocess as sp,json,hashlib
D=Path(__file__).parent;S=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';L=D/'alt';L.mkdir(exist_ok=True)
for f in (D/'new').rglob('*'):
 if f.is_file():
  p=L/f.relative_to(D/'new');p.parent.mkdir(parents=True,exist_ok=True);os.link(f,p)
f=L/'Patchelf/CLI/Flags.lean';s=f.read_text();s=s.replace('let ws ← (chosen.zip goal).mapM fun ((_,i),name) => do','let ws ← (chosen.zip goal).mapM fun ((r,i),name) => do');s=s.replace('let some (n,_) := old.find? (fun pair => pair.2 == name) | throw "dependency spelling unavailable"','let found := if (old.lookup r.2).any (· == name) then some (r.2,name) else old.find? (fun pair => pair.2 == name)\n    let some (n,_) := found | throw "dependency spelling unavailable"');f.unlink();f.write_text(s)
(D/'version').write_bytes(sp.check_output(['git','show','ceeccc32e:version'],cwd='/home/connorbaker/Packages/patchelf'))
env=dict(os.environ,LEAN_PATH=str(L));result={}
for n in ['Patchelf.CLI.Flags','Patchelf.Main']:
 f=Path(n.replace('.','/')+'.lean')
 for ext in ['.olean','.olean.private','.olean.server','.ir']:(L/f).with_suffix(ext).unlink(missing_ok=True)
 p=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=L,env=env,capture_output=True);(D/(n+'.alt.log')).write_bytes(p.stdout+p.stderr);assert p.returncode==0,(n,p.stdout,p.stderr)
 print(n,'PASS',flush=True)
