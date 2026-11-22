from paired import *
import importlib.util
sd=d/'force';sd.mkdir()
records=load(prev/'installed.json.gz')['files']
areas=(study/'Areas.lean').read_text().split('def main')[0]+'''def main (args : List String) : IO Unit := do
  let [a,b] := args | return ()
  IO.println (repr (observations (← IO.FS.readBinFile a) (← IO.FS.readBinFile b)))
'''
(sd/'Probe.lean').write_text(areas)
ln=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean';m={}
spec=importlib.util.spec_from_file_location('reader',study/'scan.py');rd=importlib.util.module_from_spec(spec);spec.loader.exec_module(rd)
for i in [12,36,37,39,40]:
 x=records[i];src=Path(x['path']);m[i]={};before=h(src.read_bytes());assert before==x['sha']
 for n,expt,editor in [('selected',x['commands']['candidate'],selected),('upstream',x['commands']['upstream'],kit.REFERENCE),('candidate',load(o/'rpath.json.gz')['files'][i]['commands']['candidate'],ed)]:
  f=sd/f'{i}-{n}';f.write_bytes(b'sentinel');wt=f.stat().st_mtime_ns
  z=sp.run([editor,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',f,src],capture_output=True);v=dict(exit=z.returncode,stderr=z.stderr.decode(),stdout=z.stdout.decode(),sha=h(f.read_bytes()),source=before)
  assert z.returncode==expt['exit']
  if not z.returncode:
   assert v['sha']==expt['sha'];v['roles']=rd.geom(f.read_bytes());v['span']=sp.check_output([ln,'--run',sd/'Probe.lean',src,f],text=True).strip()
  else:v['unchanged']=f.read_bytes()==b'sentinel' and f.stat().st_mtime_ns==wt
  m[i][n]=v
 assert h(src.read_bytes())==before
put('rpath-differences.json.gz',m);print({i:{k:a.get('span',a.get('unchanged')) for k,a in v.items()} for i,v in m.items()})
