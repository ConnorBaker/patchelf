import hashlib, json, pathlib, subprocess, sys, struct, shutil, concurrent.futures
from pathlib import Path
X,T,editor,prior=map(Path,sys.argv[1:]); X.mkdir(); sy='_ZN3nix24S3BinaryCacheStoreConfig3docB5cxx11Ev'
def run(key,source,req,force=False):
 d=X/key;d.mkdir(exist_ok=True); req=req.read_bytes().decode(); args=(['--force-rpath'] if force else [])+['--set-rpath',req,'--output']
 profile='lib' if key not in ['cli','rpath','to-run','to-rpath'] else 'cli'
 (d/'providers').symlink_to(T/profile/'providers') if not (d/'providers').exists() else None
 result={}
 for kind,exe in [('joint',editor),('original',prior)]:
  file=d/kind;r=subprocess.run([exe,*args,file,source],capture_output=True)
  row={'return':r.returncode,'error':r.stderr.decode()[-350:]};result[kind]=row
  if file.exists():
   b=file.read_bytes(); row.update(sha=hashlib.sha256(b).hexdigest(),size=len(b))
   g=json.loads((T/profile/'coordinates.json').read_text()); lo=g['lo']; span=b[lo:lo+g['oldlen']+1]
   row['pathed']=span.split(b'\x00')[0] ==req.encode()
   if key in ['changed','equal-before','gap','nul']:
    import re
    loader=re.search(r'program interpreter: ([^\]]+)',subprocess.check_output(['readelf','-lW',T/'cli/source'],text=True)).group(1)
    p=subprocess.run([loader,'--library-path',str(Path(loader).parent),T/'probe',file,sy],capture_output=True)
    row['object']=[p.returncode,p.stdout.decode().strip(),p.stderr.decode()]
 (d/'result.json').write_text(json.dumps(result,indent=2));print(key,result,flush=True)
b=bytearray((T/'cli/source').read_bytes()); off=struct.unpack_from('<Q',b,40)[0]
for i in range(struct.unpack_from('<H',b,60)[0]):
 s=struct.unpack_from('<II4QII2Q',b,off+64*i)
 if s[1]==6:
  for j in range(s[4],s[4]+s[5],16):
   if struct.unpack_from('<Q',b,j)[0]==29:struct.pack_into('<Q',b,j,15)
rp=X/'source-rpath';rp.write_bytes(b)
cases=[(n,T/n/'source',T/n/'request') for n in ['cli','lib']]+[(n,T/'watch'/n/'original',T/'lib/request') for n in ['equal-before','changed','gap','nul']]+[('rpath',rp,T/'cli/request',True),('to-run',rp,T/'cli/request'),('to-rpath',T/'cli/source',T/'cli/request',True)]
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
 list(ex.map(lambda c:run(*c),cases))

expected=json.loads((Path(__file__).parent/'controls.json').read_text())['normal']
for name in expected:
 result=json.loads((X/name/'result.json').read_text())
 for stage in ['joint','original']:
  for key in result[stage]:
   assert expected[name][stage][key]==result[stage][key],(name,stage,key)
