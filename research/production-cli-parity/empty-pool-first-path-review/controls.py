"""Recreate the pre-edit DSOs, launch a static ET_DYN and probe both hash styles."""
from pathlib import Path
import hashlib,json,os,struct,subprocess,sys
here=Path(__file__).resolve().parent
work,old,new,upstream=map(lambda p:Path(p).resolve(),sys.argv[1:])
work.mkdir()
def run(*args):
 result=subprocess.run(args,capture_output=True,text=True)
 return [result.returncode,result.stdout,result.stderr]
def mixed(raw,remove_program):
 data=bytearray(raw)
 ph=struct.unpack_from('<Q',data,32)[0]
 for i in range(struct.unpack_from('<H',data,56)[0]):
  entry=ph+56*i
  if struct.unpack_from('<I',data,entry)[0]!=2:continue
  pos=struct.unpack_from('<Q',data,entry+8)[0]
  length=struct.unpack_from('<Q',data,entry+32)[0]
  for j in range(pos,pos+length,16):
   if struct.unpack_from('<Q',data,j)[0]==10:struct.pack_into('<Q',data,j+8,0)
  if remove_program:struct.pack_into('<I',data,entry,0)
 return data
empty=work/'empty.c'
empty.write_text('__attribute__((visibility("hidden"))) int package_marker(void) { return 17; }\n')
for style in ['sysv','gnu','both']:
 one=work/(style+'-one')
 subprocess.run(['gcc','-shared','-fPIC','-nostdlib',f'-Wl,-s,--hash-style={style}',empty,'-o',one],check=True)
 (work/(style+'-mixed')).write_bytes(mixed(one.read_bytes(),False))
subprocess.run([sys.executable,here/'challenge.py',work,work/'hash',new,upstream],check=True)
src=work/'launch-section'
subprocess.run(['gcc','-shared','-fPIC','-nostdlib','-Wl,-s,-e,_start,--hash-style=gnu','-o',src,here/'launch.s'],check=True)
src.write_bytes(mixed(src.read_bytes(),True));src.chmod(0o755)
results={'before':run(src),'read':run('readelf','-dW',src),'sha':hashlib.sha256(src.read_bytes()).hexdigest()}
for name,exe in [('old',old),('new',new),('cc',upstream)]:
 out=work/('launch-'+name);out.write_bytes(b'SENTINEL')
 editor=run(exe,'--set-rpath','$ORIGIN/pkg','--output',out,src)
 results[name]=dict(editor=editor,bytes=hashlib.sha256(out.read_bytes()).hexdigest())
 if editor[0]==0:
  out.chmod(0o755)
  results[name].update(process=run(out),path=run(exe,'--print-rpath',out))
(work/'launch.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps(results,indent=2))
