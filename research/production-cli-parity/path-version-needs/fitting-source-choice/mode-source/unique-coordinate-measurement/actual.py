from pathlib import Path
import struct,sys,os,subprocess as s,json,hashlib
sdk,old,new,file=map(Path,sys.argv[1:]); b=file.read_bytes()
assert hashlib.sha256(b).hexdigest()=='55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3'
rows=[]
for p in (0x20000,0x30000):
 r=[]
 for t,v in struct.iter_unpack('<QQ',b[p:p+0x100]):
  if t==0:break
  r.append(f'{t}/{v}')
 rows.append(','.join(r))
out=[s.check_output([sdk/'bin/lean','--run','ActualRows.lean',*rows],env=dict(os.environ,LEAN_PATH=str(lp)),text=True) for lp in (old,new)]
assert out[0]==out[1]
Path('actual-results.json').write_text(json.dumps({'rows':rows,'results':out[0].splitlines()},indent=2)+'\n')
