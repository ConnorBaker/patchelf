"""Live native import and export lookup after GNU- and SysV-indexed renames."""
import argparse,hashlib,json,os,struct,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('candidate','prior','upstream','output'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
def raw_hash(blob):
 off=struct.unpack_from('<Q',blob,40)[0];size,count=struct.unpack_from('<HH',blob,58)
 for i in range(count):
  if struct.unpack_from('<I',blob,off+size*i+4)[0]==0x6ffffff6:
   pos,n=struct.unpack_from('<QQ',blob,off+size*i+24);return blob[pos:pos+n]
 return b''
with tempfile.TemporaryDirectory(prefix='hash-roles-') as tmp:
 d=Path(tmp);out={}
 (d/'provider.c').write_text('int oldname(void){return 17;} int newname(void){return 83;}')
 (d/'app.c').write_text('extern int oldname(void); int main(void){return oldname();}')
 (d/'lookup.c').write_text('#include <dlfcn.h>\nint main(int n,char**v){void*h=dlopen(v[1],RTLD_NOW); int(*f)(void)=h?dlsym(h,v[2]):0; return f?f():127;}')
 (d/'m').write_text('oldname newname\n')
 subprocess.run(['cc','-fPIC','-shared','-Wl,--hash-style=both','-o','libmarker.so','provider.c'],cwd=d,check=True)
 subprocess.run(['cc','-o','lookup','lookup.c','-ldl'],cwd=d,check=True)
 env=dict(os.environ,LD_LIBRARY_PATH=str(d))
 def run(argv):return subprocess.run(argv,cwd=d,env=env,capture_output=True,timeout=10)
 for style in ('sysv','gnu'):
  app=d/('app-'+style)
  subprocess.run(['cc','-o',app,'-Wl,--hash-style='+style,'app.c','-L.','-lmarker'],cwd=d,check=True)
  old=app.read_bytes();h=raw_hash(old);assert (not h if style=='sysv' else len(h)==16+8*struct.unpack_from('<I',h,8)[0]+4*struct.unpack_from('<I',h,0)[0])
  assert run([app]).returncode==17
  for tag,exe in [('candidate',a.candidate),('prior',a.prior),('upstream',a.upstream)]:
   dst=d/'out';r=run([exe,'--rename-dynamic-symbols','m','--output',dst,app]);assert r.returncode==0,r.stderr
   z=run([dst]);assert z.returncode==83,(tag,z.returncode,z.stderr)
   after=raw_hash(dst.read_bytes())
   if tag!='prior':assert after==h,(tag,style)
   out[style+'-'+tag]={'source':sha(old),'target':sha(dst.read_bytes()),'source_hash_bytes':h.hex(),'target_hash_bytes':after.hex(),'source_exit':17,'target_exit':83}
 (d/'m').write_text('oldname renamed_export\n')
 lib=d/'libmarker.so';assert run([d/'lookup',lib,'oldname']).returncode==17
 for tag,exe in [('candidate',a.candidate),('prior',a.prior),('upstream',a.upstream)]:
  dst=d/'renamed.so';assert run([exe,'--rename-dynamic-symbols','m','--output',dst,lib]).returncode==0
  fresh=run([d/'lookup',dst,'renamed_export']).returncode
  old=run([d/'lookup',dst,'oldname']).returncode
  retained=run([d/'lookup',dst,'newname']).returncode
  assert (fresh,old,retained)==(17,127,83)
  out['export-'+tag]={'source':sha(lib.read_bytes()),'target':sha(dst.read_bytes()),'new':fresh,'old':old,'retained':retained}
 a.output.write_text(json.dumps(out,indent=2)+'\n')
