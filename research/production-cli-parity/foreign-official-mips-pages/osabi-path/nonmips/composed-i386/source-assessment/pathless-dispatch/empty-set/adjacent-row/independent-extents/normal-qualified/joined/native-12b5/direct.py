import hashlib,json,os,subprocess,struct,sys,tempfile
from pathlib import Path
d,sdk=map(Path,sys.argv[1:])
h=lambda b:hashlib.sha256(b).hexdigest()
p=d/'product/lean'
with tempfile.TemporaryDirectory() as target:
 t=Path(target);b=(d/'inputs/versioned').read_bytes();ph,sh=struct.unpack_from('<II',b,28)
 ps,pn,ss,sn=struct.unpack_from('<4H',b,42);w=lambda i:struct.unpack_from('<I',b,i)[0]
 dp,=[ph+i*ps for i in range(pn) if w(ph+i*ps)==2];ds,=[sh+i*ss for i in range(sn) if w(sh+i*ss+4)==6]
 inputs={}
 for name,sizes in [('short',(200,200,200)),('unequal',(208,240,200)),('normal',(240,240,240)),('bad',(200,199,200))]:
  raw=bytearray(b)
  for i,n in zip((dp+16,dp+20,ds+20),sizes):struct.pack_into('<I',raw,i,n)
  f=t/name;f.write_bytes(raw);inputs[name]=f
 for name in ['absent.so','libconsumer.so']:
  f=t/name;f.write_bytes((d/'inputs'/name).read_bytes());inputs[name]=f
 env=dict(os.environ,LEAN_PATH=str(p/'.lake/build/lib/lean')+':'+str(p/'.lake/packages/Cli/.lake/build/lib/lean'))
 subprocess.run([sdk/'bin/lean','--run',d/'packet/ModeRequests.lean',*inputs.values()],env=env,check=True)
 rows={}
 for name,f in inputs.items():
  for code in (0,3):
   for tag in (15,29):
    o=t/'dest';o.write_bytes(b'sentinel')
    p1=subprocess.run([d/'candidate','--set-os-abi','linux' if code else 'sysv',*(['--force-rpath'] if tag==15 else []),'--set-rpath','$ORIGIN/libs','--output',o,f],capture_output=True)
    native=h(o.read_bytes());entry={'source':h(f.read_bytes()),'public':[p1.returncode,native,p1.stderr.decode()]}
    for lab in ('original','preferred'):
     pre=t/(name+'.'+str(code)+'.'+str(tag)+'.'+lab);out=Path(str(pre)+'.out');err=Path(str(pre)+'.error')
     assert out.exists()!=err.exists()
     entry[lab]=[0,h(out.read_bytes())] if out.exists() else [1,err.read_text()]
     if out.exists(): assert p1.returncode==0 and h(out.read_bytes())==native
    rows[str((name,code,tag))]=entry
 (d/'direct.json').write_text(json.dumps(rows,sort_keys=True,indent=2))
