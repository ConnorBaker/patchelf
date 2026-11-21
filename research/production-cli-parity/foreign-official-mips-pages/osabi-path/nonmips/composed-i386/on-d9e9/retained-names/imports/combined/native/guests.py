"""Observe lookup and startup of the controlled sources on their actual guest."""
import hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
stage,repo=map(Path,sys.argv[1:3]);base=repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9'
u=base/'retained-names/pool-users';v=base/'retained-names/imports/version-scope';generate=runpy.run_path(str(u/'generate.py'))['case'];adjust=runpy.run_path(str(v/'patches.py'))['adjusted']
orig=subprocess.check_output(['git','-C',repo,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386']); h=lambda b:hashlib.sha256(b).hexdigest()
result={}
with tempfile.TemporaryDirectory() as td:
 w=Path(td);lib=w/'guest/lib';lib.mkdir(parents=True)
 for f in ['ld-linux.so.2','libc.so.6']:shutil.copy2(stage/'usr/i686-linux-gnu/lib'/f,lib/f)
 tools=stage/'usr/bin';env=dict(LC_ALL='C',LD_LIBRARY_PATH=str(stage/'usr/lib/aarch64-linux-gnu'))
 subprocess.run([tools/'i686-linux-gnu-as','--32','-o','hook.o',u/'hook.S'],cwd=w,env=env,check=True)
 subprocess.run([tools/'i686-linux-gnu-ld','-m','elf_i386','-shared','--hash-style=sysv','-soname','hook.so','-o','hook.so','hook.o'],cwd=w,env=env,check=True)
 subprocess.run([sys.executable,u/'hook.py',w/'hook.so'],check=True);result['hookSHA']=h((w/'hook.so').read_bytes())
 def run(b,preload):
  exe=w/'program';exe.write_bytes(b);exe.chmod(0o755);args=[tools/'qemu-i386-static','-L',w/'guest','-E','LD_LIBRARY_PATH='+str(lib)]
  if preload:args+=['-E','LD_PRELOAD='+str(w/'hook.so')]
  p=subprocess.run(args+[exe],cwd=w,capture_output=True,env={'LC_ALL':'C'})
  return [p.returncode,p.stdout.decode(),p.stderr.decode('utf-8','backslashreplace').replace(str(w),'$WORK')]
 for name in ['weak','indexed','unused']:
  b=generate(orig,name);src=w/'source';src.write_bytes(b);r=result[name]={}
  r['original']=[run(b,p)for p in (False,True)]
  for phase,ed in [('8cc',stage/'previous'),('final',stage/'candidate')]:
   out=w/'out';out.write_bytes(b'sentinel')
   p=subprocess.run([ed,'--set-os-abi','linux','--force-rpath','--set-rpath','.6','--output',out,src],capture_output=True)
   if p.returncode:
    assert out.read_bytes()==b'sentinel'
    r[phase]=[p.returncode,p.stderr.decode()]
   else:r[phase]=[0,[run(out.read_bytes(),pre) for pre in (False,True)]]
  assert r['original'][0][:2]==[0,'Hello world\n']
  expected='HOOK\nHello world\n' if name!='unused' else 'Hello world\n'
  assert r['original'][1][:2]==[0,expected]
  assert r['8cc'][1][1][:2]==[0,'Hello world\n']
  assert (r['final'][0]==0)==(name=='unused')
  if name=='unused':assert r['final'][1]==r['original']
 normal_src=w/'raw';normal_src.write_bytes(orig);out=w/'normal'
 subprocess.run([stage/'candidate','--set-os-abi','linux','--set-rpath','$ORIGIN/libs','--output',out,normal_src],check=True)
 noimports=adjust(out.read_bytes(),'unselected');bad=adjust(noimports,'wrong-hash');weak=adjust(bad,'weak')
 result['startup']={}
 for name,b,rc,warning in [('valid',noimports,0,False),('bad-unused',bad,1,False),('weak-unused',weak,0,True)]:
  obs=run(b,False);assert obs[0]==rc and ('weak version' in obs[2])==warning,(name,obs);result['startup'][name]={'input':h(b),'guest':obs}
print(json.dumps(result,indent=2))
