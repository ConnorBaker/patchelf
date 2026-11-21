from pathlib import Path
import os,json,stat,shutil,time,sys
D=Path('/tmp/patchelf-native-b192-frozen');OUT=Path('/home/connorbaker/Packages/patchelf-lean-rebased/research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/registered-batch/native-b192f052');targets=[D,Path('/tmp/patchelf-production-suite-mo5suxcq'),Path('/tmp/patchelf-c6-suite-yIs0vx3G')];prefixes=list(map(str,targets));skip={'.git','node_modules','.cache'}
def hit(x):return any(x==p or x.startswith(p+'/')for p in prefixes)
def links():
 found=[];visited=0
 roots=[Path('/dev/shm')]+[p for p in Path('/tmp').iterdir()if p.name.startswith(('patchelf','i386','mips','lean'))]+list(Path('/home/connorbaker/Packages').glob('patchelf*'))
 def walk(p):
  nonlocal visited
  if hit(str(p)):return
  try:
   if p.is_symlink():
    raw=os.readlink(p);to=os.path.normpath(raw if raw.startswith('/')else str(p.parent/raw))
    resolved=os.path.realpath(p)
    if hit(to) or hit(resolved):found.append([str(p),to,resolved])
   elif p.is_dir():
    visited+=1
    for x in p.iterdir():
     if x.name not in skip:walk(x)
  except(OSError,PermissionError):pass
 for p in roots:walk(p)
 return dict(incoming=found,visited_directories=visited,scope='all/dev/shm;top/tmp patchelf*,i386*,mips*,lean*;Packages/patchelf*;exclude.git,node_modules,.cache')
def processes():
 out=[]
 for p in Path('/proc').iterdir():
  if not p.name.isdigit():continue
  for q in [p/'cwd',p/'exe',*(p/'fd').glob('*')]:
   try:
    x=os.readlink(q)
    if hit(x):out.append([str(q),x])
   except OSError:pass
  try:
   for line in (p/'maps').read_text().splitlines():
    x=line.split()[-1]
    if hit(x):out.append([str(p/'maps'),x])
  except OSError:pass
 return out
pre=links();ps=processes();allowed=[]
(OUT/'cleanup-preflight.json').write_text(json.dumps(dict(pre=pre,process_references=ps),indent=2)+'\n')
if '--audit-only' in sys.argv:
 print({'incoming_links':len(pre['incoming']),'process_references':len(ps),'visited_directories':pre['visited_directories']});raise SystemExit(0)
assert all(x in allowed for x in pre['incoming']),f"{len(pre['incoming'])} incoming links; see cleanup-preflight.json";assert not ps,ps
inodes={};regular=symlinks=logical=0
for root in targets:
 paths=[root]if root.is_file()else[root,*root.rglob('*')]
 for p in paths:
  s=p.lstat()
  if stat.S_ISLNK(s.st_mode):symlinks+=1
  elif stat.S_ISREG(s.st_mode):
   regular+=1;logical+=s.st_size;k=(s.st_dev,s.st_ino)
   if k not in inodes:inodes[k]=[0,s.st_nlink,s.st_blocks*512]
   inodes[k][0]+=1
reclaimed=sum(x[2]for x in inodes.values()if x[0]==x[1])
for p in targets:
 if p.is_dir():shutil.rmtree(p)
 else:p.unlink()
post=links();assert not post['incoming'];assert not processes()
r=dict(retired=list(map(str,targets)),regular_files=regular,symlinks=symlinks,logical_bytes=logical,last_link_allocated_bytes=reclaimed,pre=pre,post=post,process_references=ps,retained=['verified native archive and sealed Git receipt only'])
pointer=Path('/tmp/patchelf-native-b192-current')
if pointer.is_file() and pointer.read_text().strip()==str(D):pointer.unlink()
r['pointer_removed']=not pointer.exists()
(OUT/'cleanup.json').write_text(json.dumps(r,indent=2)+'\n');print({k:v for k,v in r.items()if k not in ['pre','post']})
