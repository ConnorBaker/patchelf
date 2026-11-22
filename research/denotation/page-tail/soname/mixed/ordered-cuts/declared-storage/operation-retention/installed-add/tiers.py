from pathlib import Path
import subprocess as sp,hashlib,json
d=Path(__file__).parent.resolve();repo=Path.home()/'Packages/patchelf-lean-rebased';h=lambda b:hashlib.sha256(b).hexdigest();scopes={}
for rev,p in [('c4477979b929957cd99181285e514441f3cfa1a8','upper'),('106c9c7a41230be4d1008bf230ca64e298ee2887','shared')]:
 upper=d/p;assert not any(x.is_symlink() for x in upper.rglob('*'));roster={}
 for f in sorted(upper.rglob('*.olean')):
  n=f.relative_to(upper).as_posix()[:-len('.olean')];roster[n]={}
  for ext in ['.olean','.olean.private','.olean.server','.ir']:
   q=upper/(n+ext)
   if q.exists():roster[n][ext]=h(q.read_bytes())
  if n.startswith('Patchelf/'):roster[n]['sourceGitSHA256']=h(sp.check_output(['git','-C',repo,'show',rev+':lean/'+n+'.lean']))
 scopes[rev]=roster
print({n:len(m) for n,m in scopes.items()})
import gzip
(d/'packet/tiers.json.gz').write_bytes(gzip.compress(json.dumps(scopes,indent=1).encode(),mtime=0))
