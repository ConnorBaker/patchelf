#!/usr/bin/env python3
"""One owned comparator retirement; metadata-only incoming links, scoped pointers and own-user processes."""
from pathlib import Path
import os,sys,json,stat,collections,shutil,subprocess,time
P=Path(__file__).resolve().parent; D=Path('/dev/shm/equal-needed-545qv2zj');pointer=Path('/dev/shm/equal-needed-current')
postOnly='--post-only' in sys.argv
if not postOnly: assert (D/'product.json').exists()
if not postOnly: assert (D/'publication.txt').read_text().startswith('309d0736860bc6525cad35d43116e97d52d06fc6\n')
roots=[Path('/dev/shm')]
# Known project temporary envelopes, not unrelated Nix builds or arbitrary machine trees.
prefixes=('patchelf','i386','mips','elf-','lean-','grow-','remove-','compound-','dispatch-','batch-add','add-certified','terminal-','adapter-','version-binding','compact-selected','ordered-section','fitting-source','direct-remove','equal-needed','grouped-slots')
roots += [p for p in Path('/tmp').iterdir()if p.name.startswith(prefixes)]
roots += [p for p in Path('/home/connorbaker/Packages').glob('patchelf*')if p.is_dir()]
roots += [Path.home()/'.cache/patchelf-research']
for repo in [Path('/home/connorbaker/Packages/patchelf'),Path('/home/connorbaker/Packages/patchelf-lean-rebased')]:
 z=subprocess.run(['git','worktree','list','--porcelain'],cwd=repo,capture_output=True,text=True,check=True)
 roots += [Path(x[9:])for x in z.stdout.splitlines()if x.startswith('worktree ')]
# Follow the registered external pointer roots as well as the known-prefix inventory.
for registry in [Path('/dev/shm'),Path('/tmp')]:
 for pointerFile in registry.iterdir():
  try:
   if pointerFile.is_symlink() or not pointerFile.is_file() or pointerFile.stat().st_size>16384:continue
   if not any(t in pointerFile.name for t in ['current','pointer','custody','owner','active']):continue
   text=pointerFile.read_text()
   values=text.splitlines()
   try:
    value=json.loads(text)
    def strings(x):
     if isinstance(x,str):return [x]
     if isinstance(x,dict):return sum((strings(y)for y in x.values()),[])
     if isinstance(x,list):return sum((strings(y)for y in x),[])
     return []
    values+=strings(value)
   except ValueError:pass
   for value in values:
    q=Path(value.strip())
    if q.is_absolute() and str(q).startswith(('/dev/shm/','/tmp/','/home/connorbaker/Packages/','/home/connorbaker/.cache/patchelf-research/')) and q.exists():roots.append(q)
  except (OSError,UnicodeError):pass
roots=sorted(set(p.resolve()for p in roots if p.exists() and not p.name.startswith(("nix-build-","nix-shell-"))),key=lambda p:(len(p.parts),str(p)))
roots=[p for i,p in enumerate(roots)if not any(q==p or q in p.parents for q in roots[:i])]
def under(p):return p==D or D in p.parents
def touches(p):
 pending=list(p.parts[1:]);current=Path(p.anchor);seen=set()
 while pending:
  current=current/pending.pop(0)
  if under(current):return True
  if current.is_symlink():
   key=str(current)
   if key in seen:return False
   seen.add(key);target=Path(os.readlink(current))
   nxt=target if target.is_absolute() else current.parent/target
   nxt=Path(os.path.abspath(nxt));pending=list(nxt.parts[1:])+pending;current=Path(nxt.anchor)
 return False
def scan():
 links=[];count=0;errors=[];visited=set()
 for root in roots:
  if under(root):continue
  iterator=[(root.parent,[],[root.name])]if not root.is_dir()else os.walk(root,followlinks=False)
  for parent,dirs,files in iterator:
   parent=Path(parent)
   dirs[:]=[n for n in dirs if n not in ['.git'] and not under(parent/n)]
   for n in dirs+files:
    p=parent/n
    try:
     if p.is_symlink():
      count+=1
      if touches(p):links.append(str(p))
    except OSError as e:errors.append([str(p),e.errno])
 pointers=[]
 for root in [Path('/dev/shm'),Path('/tmp')]:
  for p in root.iterdir():
   if p==pointer or p.is_symlink() or not p.is_file() or p.stat().st_size>16384:continue
   if any(t in p.name for t in ['current','pointer','custody','owner','active']):
    try:
     if str(D).encode() in p.read_bytes():pointers.append(str(p))
    except OSError as e:errors.append([str(p),e.errno])
 excluded=set();pid=os.getpid()
 while pid>1:
  excluded.add(pid)
  try:pid=int(Path(f'/proc/{pid}/stat').read_text().rsplit(')',1)[1].split()[1])
  except (OSError,ValueError):break
 processes=[]
 for proc in Path('/proc').iterdir():
  if not proc.name.isdigit()or int(proc.name)in excluded:continue
  try:
   if proc.stat().st_uid!=os.getuid():continue
   kinds=[]
   for n in ['cwd','exe']:
    if under(Path(os.readlink(proc/n))):kinds.append(n)
   if str(D).encode()in(proc/'cmdline').read_bytes():kinds.append('argument')
   for fd in (proc/'fd').iterdir():
    try:
     if under(Path(os.readlink(fd))):kinds.append('open-file');break
    except OSError:pass
   if str(D).encode()in(proc/'maps').read_bytes():kinds.append('mapped-file')
   if kinds:processes.append({'pid':int(proc.name),'kinds':kinds})
  except (FileNotFoundError,ProcessLookupError,PermissionError):pass
 return dict(symlinksExamined=count,incoming=links,pointerReferences=pointers,processReferences=processes,errors=errors)
if postOnly:
 report=scan();report['scope']=[str(x)for x in roots];(P/'post-registry-scan.json').write_text(json.dumps(report,indent=2)+'\n');assert not any(report[k]for k in ['incoming','pointerReferences','processReferences','errors']),report;print('expanded registered roots clean',len(roots));sys.exit()
before=scan();assert not any(before[k]for k in ['incoming','pointerReferences','processReferences','errors']),before
inodes={};entries=0
for parent,dirs,files in os.walk(D,followlinks=False):
 for n in files:
  st=(Path(parent)/n).lstat();entries+=1;k=(st.st_dev,st.st_ino)
  if stat.S_ISREG(st.st_mode):
   if k not in inodes:inodes[k]=[0,st.st_nlink,st.st_blocks*512,st.st_size]
   inodes[k][0]+=1
planned=sum(x[2]for x in inodes.values()if x[0]>=x[1]);allocated=sum(x[2]for x in inodes.values());apparent=sum(x[3]for x in inodes.values())
assert pointer.read_text().strip()==str(D)
shutil.rmtree(D);pointer.unlink()
after=scan();assert not D.exists()and not pointer.exists();assert not any(after[k]for k in ['incoming','pointerReferences','processReferences','errors']),after
report=dict(owner='/root/path_proof_recovery',target=str(D),ownedPointer=str(pointer),scope=[str(x)for x in roots],excluded='.git object databases; unrelated temporary roots and Nix builds; no whole-machine or environment scan',borrowers='ordered_imports donor released; needed_argv and reuse_challenge/public_cases fixture/tier borrowers explicitly released; root notified before retirement',before=before,after=after,regularEntries=entries,uniqueInodes=len(inodes),uniqueAllocatedBytes=allocated,uniqueApparentBytes=apparent,recoveredLastLinkAllocatedBytes=planned,removed=True)
(P/'cleanup.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:report[k]for k in ['regularEntries','uniqueInodes','uniqueAllocatedBytes','recoveredLastLinkAllocatedBytes','removed']},indent=2))
