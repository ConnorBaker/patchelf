from pathlib import Path
import os,subprocess as sp,json,gzip,hashlib
D=Path(__file__).parent;S=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();old=json.load(gzip.open(D/'new.gz','rt'));out={}
for n,x in old.items():
 f=D/'alt'/Path(n.replace('.','/')+'.lean');ds={}
 for q in sp.check_output([S/'lean','--deps',str(f)],cwd=D/'alt',env=dict(os.environ,LEAN_PATH=str(D/'alt')),text=True).splitlines():
  p=Path(q)
  if p.is_relative_to(D/'alt'):ds[str(p.relative_to(D/'alt').with_suffix('')).replace('/','.')]=sha(p)
 src=f.read_text();out[n]=dict(source=sha(f),facets={e:sha(f.with_suffix(e))for e in x['facets']},direct=ds,physical=len(src.splitlines()),nonblank=sum(bool(l.strip())for l in src.splitlines()))
 if n not in ['Patchelf.CLI.Flags','Patchelf.Main']:assert out[n]==x,n
with gzip.open(D/'alt.gz','wt')as f:json.dump(out,f,sort_keys=True)
print('whole',len(out),sum(v['physical']for v in out.values()),sum(len(v['direct'])for v in out.values()))
