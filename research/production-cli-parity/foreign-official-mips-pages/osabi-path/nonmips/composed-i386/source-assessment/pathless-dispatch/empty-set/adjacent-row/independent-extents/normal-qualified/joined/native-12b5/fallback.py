"""Compare original reader availability, legacy fallback, and write-before-warning."""
from pathlib import Path
import subprocess,sys,os,struct,hashlib,tempfile,json
d,sdk=map(Path,sys.argv[1:]);h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 w=Path(tmp)
 b=(d/'inputs/versioned').read_bytes(); ph,sh=struct.unpack_from('<II',b,28)
 ps,pn,ss,sn=struct.unpack_from('<4H',b,42); seg=[struct.unpack_from('<8I',b,ph+i*ps) for i in range(pn)]
 dyn,=[p for p in seg if p[0]==2]; rows={}
 for p in range(dyn[1],dyn[1]+dyn[4],8):
  t,val=struct.unpack_from('<II',b,p)
  if not t:break
  rows[t]=p
 cases={'original':b,'startup-J':(d/'witness/startup-J').read_bytes()}
 for tag,value in [(6,0),(11,15),(0x6ffffffe,0),(0x6fffffff,2),(0x6ffffff0,0),(0x6ffffff0,0xffffffff)]:
  if tag not in rows:continue
  a=bytearray(b);struct.pack_into('<I',a,rows[tag]+4,value);cases[f'tag-{tag}-{value}']=a
 for ix in (1,12,27,28):
  for label,source in [('valid',b),('veto',cases['startup-J'])]:
   offset=struct.unpack_from('<I',source,32)[0]
   a=bytearray(source);struct.pack_into('<I',a,offset+ix*ss,0);cases[f'unnamed-{ix}-{label}']=a
 for k,v in cases.items():(w/k).write_bytes(v)
 pre=d/'product/lean/.lake';env=dict(os.environ,LEAN_PATH=str(pre/'build/lib/lean')+':'+str(pre/'packages/Cli/.lake/build/lib/lean'))
 records=subprocess.check_output([sdk/'bin/lean','--run',d/'packet/SourceReads.lean',*cases],cwd=w,env=env,text=True)
 results={k:{'source':h(bytes(v))} for k,v in cases.items()}
 for row in records.splitlines():
  n,imp,dr=row.split('\t');results[n].update(originalImports=imp,direct=dr)
 for key,row in results.items():
  for force in (False,True):
   for ed in ('previous','candidate'):
    dst=w/'dest';dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
    args=[d/ed,*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/libs','--output',dst,w/key]
    p=subprocess.run(args,capture_output=True);raw=dst.read_bytes()
    x=row[f'{force}-{ed}']=[p.returncode,h(raw),p.stdout.decode(),p.stderr.decode(),dst.stat().st_mode&0o777]
    assert (w/key).read_bytes()==cases[key] and x[-1]==0o640
    if p.returncode:assert raw==b'SENTINEL'
   # A write failure with no output path tests that the success warning cannot precede writing.
   if key=='unnamed-1-valid':
    p=subprocess.run([d/'candidate','--set-rpath','$ORIGIN/libs','--output',w/'missing/file',w/key],capture_output=True)
    row['failed-write']=[p.returncode,p.stderr.decode().replace(str(w),'$WORK')]
 (d/'fallback.json').write_text(json.dumps(results,sort_keys=True,indent=2))
