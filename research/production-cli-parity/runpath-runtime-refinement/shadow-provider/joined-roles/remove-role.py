import hashlib,json,shutil,struct,subprocess,sys
from pathlib import Path
exe,source,guest,sysroot,work=map(Path,sys.argv[1:]);work.mkdir()
for name in ['a','b']:shutil.copytree(source.parent/name,work/name)
original=source.read_bytes();src=work/'original';src.write_bytes(original); src.chmod(0o755)
def run(*xs): return subprocess.run(xs,cwd=work,capture_output=True,timeout=20)
def lookup(path):
 data=path.read_bytes();meaning=[]
 for origin,pool in [(0x3f54,0x1000),(0x6f54,0x5000)]:
  values=[]
  for pos in range(origin,origin+0x100,8):
   tag,index=struct.unpack_from('<II',data,pos)
   if not tag:break
   if tag in [1,15,29]:
    start=pool+index;values.append((tag,data[start:data.index(0,start)].decode()))
  meaning.append(values)
 return meaning
def observe(path):
  worlds=[run(guest,'-L',sysroot,*env,path).returncode for env in [[],['-E','LD_LIBRARY_PATH='+str(work/'a')],['-E','LD_LIBRARY_PATH='+str(work/'b')]]]
  return dict(sha=hashlib.sha256(path.read_bytes()).hexdigest(),meaning=lookup(path),worlds=worlds,needed=run(exe,'--print-needed',path).stdout.decode().strip(),path=run(exe,'--print-rpath',path).stdout.decode().strip())
record={'source':observe(src)}
for name in ['first','again']:
 target=work/name;target.write_bytes(b'sentinel');target.chmod(0o755)
 p=run(exe,'--remove-rpath','--output',target,src)
 if p.returncode:
  assert target.read_bytes()==b'sentinel'
  record[name]={'error':p.stderr.decode().strip(),'exit':p.returncode};break
 record[name]=observe(target)
 if name=='again':assert src.read_bytes()==target.read_bytes()
 src=target
assert source.read_bytes()==original
print(json.dumps(record,indent=2))
