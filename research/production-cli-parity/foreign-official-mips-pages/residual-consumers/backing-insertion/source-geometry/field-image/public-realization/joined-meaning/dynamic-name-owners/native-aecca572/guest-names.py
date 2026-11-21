from pathlib import Path
import tempfile,subprocess,os,sys,json,hashlib,shutil
d=Path(sys.argv[1]);result=[]
for f in sorted((d/'new-inputs').iterdir()):
 if f.suffix=='.py':continue
 with tempfile.TemporaryDirectory() as tmp:
  t=Path(tmp);lib=t/'libs';shutil.copytree(d/'split/libs',lib);exe=t/'main';isExe=f.name.startswith('free.elf');target=exe if isExe else lib/'libfoo.so';shutil.copyfile(d/'fixtures/free.elf',exe);exe.chmod(0o755);req='/nonexistent:$ORIGIN/libs' if isExe else '$ORIGIN/libss'
  for tool in ('source','candidate','reference'):
   if tool=='source':shutil.copyfile(f,target)
   else:
    o=t/'out';p=subprocess.run([d/tool,'--force-rpath','--set-rpath',req,'--output',o,f],capture_output=True);assert not p.returncode;shutil.copyfile(o,target)
   exe.chmod(0o755);argv=[d/'guest/usr/bin/qemu-mipsel-static','-L',d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu','-E','LD_LIBRARY_PATH='+str(lib),exe]
   def run():
    p=subprocess.run(argv,capture_output=True,env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV']},timeout=8);return [p.returncode,p.stdout.decode(errors='replace'),p.stderr.decode(errors='replace')]
   withbar=run();(lib/'libbar.so').rename(t/'held');without=run();(t/'held').rename(lib/'libbar.so')
   result.append(dict(source=f.name,editor=tool,output=hashlib.sha256(target.read_bytes()).hexdigest(),withProviders=withbar,barWithdrawn=without))
(d/'guest-names.json').write_text(json.dumps(result,indent=2)+'\n')
