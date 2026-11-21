"""Exercise standalone SET on source-selected imports and observe the guest provider."""
import hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
root,repo,editor,out = map(Path,sys.argv[1:])
base=repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9/retained-names'
u=base/'pool-users'; gen=runpy.run_path(str(u/'generate.py'))['case']
h=lambda b:hashlib.sha256(b).hexdigest()
results={}
with tempfile.TemporaryDirectory() as td:
 w=Path(td);lib=w/'guest/lib';lib.mkdir(parents=True);tool=root/'usr/bin'
 for n in ('ld-linux.so.2','libc.so.6'):shutil.copy2(root/'usr/i686-linux-gnu/lib'/n,lib/n)
 env=dict(LC_ALL='C',LD_LIBRARY_PATH=str(root/'usr/lib/aarch64-linux-gnu'))
 subprocess.run([tool/'i686-linux-gnu-as','--32','-o','hook.o',u/'hook.S'],cwd=w,env=env,check=True)
 subprocess.run([tool/'i686-linux-gnu-ld','-m','elf_i386','-shared','--hash-style=sysv','-soname','hook.so','-o','hook.so','hook.o'],cwd=w,env=env,check=True)
 subprocess.run([sys.executable,u/'hook.py',w/'hook.so'],check=True)
 def guest(path):
  ans=[]
  for hook in (False,True):
   args=[tool/'qemu-i386-static','-L',lib.parent,'-E','LD_LIBRARY_PATH='+str(lib)]
   if hook:args+=['-E','LD_PRELOAD='+str(w/'hook.so')]
   p=subprocess.run(args+[path],cwd=w,env={'LC_ALL':'C'},capture_output=True)
   ans.append([p.returncode,p.stdout.decode(),p.stderr.decode(errors='backslashreplace').replace(str(w),'$WORK')])
  return ans
 for name in ('base','indexed','weak','unused','file','aux'):
  original=(root/'inputs/versioned').read_bytes()
  b=original if name=='base' else gen(original,name)
  src=w/'src';src.write_bytes(b);src.chmod(0o755)
  actual=results[name]={'source':h(b),'original':guest(src)}
  for force in (False,True):
   dest=w/'out';dest.write_bytes(b'sentinel');dest.chmod(0o750)
   args=(['--force-rpath'] if force else [])+['--set-rpath','.6','--output',str(dest),str(src)]
   p=subprocess.run([editor,*args],capture_output=True)
   row=actual[str(force)]={'status':p.returncode,'sha':h(dest.read_bytes()),'stdout':p.stdout.decode(),'stderr':p.stderr.decode()}
   if p.returncode==0:row['guest']=guest(dest)
   else:assert dest.read_bytes()==b'sentinel'
   assert src.read_bytes()==b and dest.stat().st_mode&0o777==0o750
out.write_text(json.dumps(results,sort_keys=True,indent=2))
