from pathlib import Path
import subprocess,json,sys,shutil,tempfile,os
d=Path(sys.argv[1]);s=d/'split';res={}
for tag in [15,29]:
 f=s/f'{tag}-stale-mode.package';args=['--force-rpath'] if tag==15 else []
 with tempfile.TemporaryDirectory() as temp:
  root=Path(temp);app=root/'main';libs=root/'libs';shutil.copytree(s/'libs',libs)
  subprocess.run([d/'candidate',*args,'--set-rpath','$ORIGIN/libs','--output',app,f],check=True);app.chmod(0o755)
  def guest():
   r=subprocess.run([d/'guest/usr/bin/qemu-mipsel-static','-L',d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu',app],capture_output=True,env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV']});return [r.returncode,r.stdout.decode(),r.stderr.decode()]
  original=guest();foo=libs/'libfoo.so';data=(d/'fixtures/provider.elf.prepared').read_bytes();assert data.count(b'/nonexistent\0')==1;foo.write_bytes(data.replace(b'/nonexistent\0',b'$ORIGIN'.ljust(13,b'\0')));own=guest();(libs/'libbar.so').unlink();absent=guest();res[tag]=[original,own,absent];assert [original[0],own[0],absent[0]]==[46 if tag==15 else 127,46,127]
(d/'role-search.json').write_text(json.dumps(res,indent=2)+'\n')
