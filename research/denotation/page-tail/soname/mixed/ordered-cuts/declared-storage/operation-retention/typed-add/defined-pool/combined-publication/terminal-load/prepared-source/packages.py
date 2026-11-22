"""Replay the four frozen installed FORCE edits and the final counted-alias checks."""
from pathlib import Path
import sys,gzip,json,os,hashlib,subprocess as sp,tarfile,struct,runpy
T,S,B,F=map(Path,sys.argv[1:5]);grp=sys.argv[5];env=os.environ|{'LEAN_PATH':str(T/grp)};sha=lambda b:hashlib.sha256(b).hexdigest()
w=T/(grp+'-installed');w.mkdir(exist_ok=True);expected=json.load(gzip.open(B/'results.json.gz','rt'))
rec={}
with tarfile.open(B/'subjects.tar.xz') as archive:
 for i in ('12','36','37','40'):
  inp=w/(i+'-src');out=w/(i+'-dst');inp.write_bytes(archive.extractfile(i+'/src').read())
  sp.run([S/'lean','--run',T/'MainOnly.lean','--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out,inp],env=env,capture_output=True,check=True)
  observed=dict(l.split('=',1) for l in sp.check_output([S/'lean','--run',B/'Read.lean',inp,out],env=env,text=True).strip().splitlines())
  h=sha(out.read_bytes());assert h==expected['exactFiles'][i+'/candidate'] and observed==expected['read'][i]['masked']
  rec[i]={'sha':h,'obs':observed}
old=runpy.run_path(str(F/'replay.py'));b=bytearray(gzip.decompress(old['SOURCE'].read_bytes()));struct.pack_into('<Q',b,65016,126)
src=w/'alias';out=w/'out';src.write_bytes(b);pins=json.load((F/'bindings.json').open())
lines=sp.check_output([S/'lean','--run',F/'Final.lean',src,out],env=env,text=True).splitlines();assert lines==pins['endpoints'] and sha(out.read_bytes())==pins['countedSha']
rec['counted']={'sha':pins['countedSha'],'endpoints':lines};(T/(grp+'-packages.json')).write_text(json.dumps(rec,sort_keys=True))
