import subprocess,shutil,sys,json,tempfile
from pathlib import Path
w=Path.cwd();out=[]
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp);q=p/'qemu'
 shutil.copy(w/'kit/usr/bin/qemu-i386-static',q)
 (p/'guest/lib').mkdir(parents=True); (p/'libs').mkdir()
 shutil.copy(w/'app',p/'app');shutil.copy(w/'ld-linux.so.2',p/'guest/lib/ld-linux.so.2')
 for file in ['libconsumer.so','absent.so','f664.libconsumer.so.run.same.out','f664.libconsumer.so.rpath.same.out']+sorted(x.name for x in w.glob('f664.absent.so.*.out')):
  shutil.copy(w/file,p/'libconsumer.so')
  dep=p/'libdep.so'
  if 'growing' in file:dep=p/'libs/libdep.so'
  shutil.copy(w/'libdep.so',dep)
  if dep.parent.name=='libs': (p/'libdep.so').unlink(missing_ok=True)
  fallback=['-E','LD_LIBRARY_PATH=.'] if file=='absent.so' else []
  r=subprocess.run([q,'-L','guest','-E','LD_DEBUG=bindings',*fallback,'./app'],cwd=p,capture_output=True,text=True)
  chosen=[s.split(':',1)[-1].strip() for s in r.stderr.splitlines() if 'libconsumer.so [0] to' in s and 'answer' in s]
  print(file,r.returncode,chosen,flush=True)
  assert r.returncode==42 and chosen,r.stderr[-400:]
  out.append([file,fallback,r.returncode,chosen])
(w/'guests.json').write_text(json.dumps(out,indent=2)+'\n')
