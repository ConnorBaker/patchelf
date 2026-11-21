from pathlib import Path
import json,shutil,subprocess as sp,hashlib,tempfile
D=Path.cwd(); data=D/'data'; root=D/'guestkit'; q=root/'usr/bin/qemu-i386-static'; libs=root/'cross-i386/prefix/usr/i686-linux-gnu/lib'
with tempfile.TemporaryDirectory(dir=D) as stage:
 w=Path(stage);shutil.copytree(libs,w/'lib');p=w/'local';p.mkdir()
 result={}
 for src in sorted(data.glob('*.2')):
  out=Path(str(src)+('.missing-combinedcompact' if 'stripped' in src.name else '.missing-combinedsparse'));a,b=src.read_bytes(),out.read_bytes();delta=[(i,x,y) for i,(x,y) in enumerate(zip(a,b)) if x!=y];assert len(delta)>0
  record={'bytes':len(b),'source':hashlib.sha256(a).hexdigest(),'output':hashlib.sha256(b).hexdigest(),'delta':delta,'guests':{}}
  for which,file,spelling in [('source',src,'libfoo.so'),('edited',out,'foo')]:
   shutil.copyfile(file,w/'app');(w/'app').chmod(0o755)
   for flavor in ['installed','withdrawn','wrong-basename','no-bar']:
    for name in ['libfoo.so','foo','libbar.so']:(p/name).unlink(missing_ok=True)
    if flavor in ['installed','no-bar']:shutil.copyfile(data/'libfoo.so',p/spelling)
    if flavor=='wrong-basename':shutil.copyfile(data/'libfoo.so',p/('libfoo.so' if spelling=='foo' else 'foo'))
    if flavor!='no-bar':shutil.copyfile(data/'libbar.so',p/'libbar.so')
    want=0 if flavor=='installed' else 127
    for eager in [False,True]:
     x=sp.run([q,'-L',w,'-E',f'LD_LIBRARY_PATH={p}',*(['-E','LD_BIND_NOW=1'] if eager else []),w/'app'],capture_output=True)
     assert x.returncode==want,(file,flavor,x.stderr)
     if want==0:assert x.stdout==f'_DYNAMIC libbar.so {spelling} libc.so.6\nPT_DYNAMIC libbar.so {spelling} libc.so.6\n'.encode(),x.stdout
     else:assert (('libbar.so' if flavor=='no-bar' else spelling)+':').encode() in x.stderr,x.stderr
     record['guests'][f'{which}/{flavor}/{eager}']=[x.returncode,x.stdout.decode(),x.stderr.decode().replace(stage,'$PKG')]
  result[src.name]=record
 print(json.dumps(result,indent=2))
