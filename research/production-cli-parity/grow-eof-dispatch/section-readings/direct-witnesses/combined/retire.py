import os,pathlib,json,stat,collections,shutil,time
R=pathlib.Path('/dev/shm/grow-readings-875zrp8r');pointer=pathlib.Path('/dev/shm/grow-readings-current');out=pathlib.Path('/home/connorbaker/Packages/patchelf-lean-rebased/research/production-cli-parity/grow-eof-dispatch/section-readings/direct-witnesses/combined/cleanup.json')
prefixes=('patchelf','i386','mips','elf-','lean-','section-','path-','grow-','version-','compound-','f213-','formal-','wp-','runtime-','mapped-','proof-','pool-','rolewise-','upstream-link-')
roots=[pathlib.Path(x) for x in ['/dev/shm','/home/connorbaker/Packages/patchelf','/home/connorbaker/Packages/patchelf-lean-rebased','/home/connorbaker/Packages/patchelf-lean-audit','/home/connorbaker/.cache/patchelf-research'] if pathlib.Path(x).exists()]
roots += [p for p in pathlib.Path('/tmp').iterdir() if p.is_symlink() or p.name.startswith(prefixes)]
def inside(p):return p==str(R) or p.startswith(str(R)+'/')
def crosses(p):
 p=os.path.abspath(p);parts=collections.deque(p.split('/'));cur='/';seen=set()
 while parts:
  c=parts.popleft()
  if c in ('','.'):continue
  if c=='..':cur=os.path.dirname(cur);continue
  cur=os.path.join(cur,c)
  if inside(cur):return True
  if os.path.islink(cur):
   if cur in seen:return False
   seen.add(cur);t=os.readlink(cur)
   if os.path.isabs(t):cur='/';parts.extendleft(reversed(t.split('/')))
   else:cur=os.path.dirname(cur);parts.extendleft(reversed(t.split('/')))
 return False
def inventory():
 nodes={};files=0;links=0;total=0
 for d,ds,fs in os.walk(R,followlinks=False):
  for n in ds+fs:
   p=pathlib.Path(d)/n;s=p.lstat()
   if stat.S_ISLNK(s.st_mode):links+=1
   elif stat.S_ISREG(s.st_mode):
    files+=1;k=(s.st_dev,s.st_ino)
    if k not in nodes:nodes[k]=[s,0]
    nodes[k][1]+=1
 return nodes,files,links
nodes,files,links=inventory()
def guard():
 incoming=[];errors=[];count=0
 import subprocess as sp
 scan=sp.run(['find','-P',*[str(r) for r in roots],'-path',str(R),'-prune','-o','-type','l','-print0'],capture_output=True)
 if scan.returncode:errors.append({'operation':'find','returncode':scan.returncode,'error_bytes':len(scan.stderr)})
 for raw in scan.stdout.split(b'\0'):
  if not raw:continue
  p=os.fsdecode(raw);count+=1
  try:
   if crosses(p):incoming.append(p)
  except FileNotFoundError:pass
  except OSError as e:errors.append({'operation':'link','path':p,'errno':e.errno})
 procs=[];excluded_uids=collections.Counter();protected=[];selfs={os.getpid()};p=os.getppid()
 while p>1 and p not in selfs:
  selfs.add(p)
  try:p=int(pathlib.Path('/proc',str(p),'stat').read_text().split(') ')[1].split()[1])
  except (OSError,ValueError,IndexError):break
 for proc in pathlib.Path('/proc').iterdir():
  if not proc.name.isdigit() or int(proc.name) in selfs:continue
  try:
   uid=proc.stat().st_uid
   if uid!=os.getuid():excluded_uids[uid]+=1;continue
   comm=(proc/'comm').read_text().strip()
   if comm in ['systemd','(sd-pam)','sshd','gpg-agent']:
    protected.append({'pid':int(proc.name),'comm':comm});continue
   hit=[]
   for name in ['cwd','exe']:
    p=proc/name
    if crosses(str(p)):hit.append(name)
   for p in (proc/'fd').iterdir():
    try:
     s=p.stat()
     if crosses(str(p)) or (s.st_dev,s.st_ino) in nodes:hit.append('fd:'+p.name)
    except (FileNotFoundError,PermissionError,ProcessLookupError):pass
   if str(R).encode() in (proc/'maps').read_bytes():hit.append('maps')
   # Inspect only whether target path occurs; never store arbitrary argv or environment.
   if str(R).encode() in (proc/'cmdline').read_bytes():hit.append('argv')
   if hit:procs.append({'pid':int(proc.name),'handles':hit})
  except (FileNotFoundError,ProcessLookupError):pass
  except PermissionError:errors.append({'operation':'process','pid':int(proc.name)})
 return {'roots':[str(r) for r in roots],'symlinks_inspected':count,'incoming':incoming,'processes':procs,'excluded_other_uid_counts':dict(excluded_uids),'excluded_protected_services':protected,'errors':errors}
pre=guard();record={'product':'c92c8d1436b2352795c68f6a4abe5803fe658df2','evidence':'33f8e43da1dab474ecf4d9238605a2c6a7cd4185','target':str(R),'scan_scope':'Registered project/workspace/cache roots and known project-related /tmp prefixes plus top-level symlinks; unrelated Nix builds excluded by root direction. Earlier all-/tmp and overbroad workspace enumerations stopped before deletion for scope/performance, no failed guard suppressed.','all_named_loans_released':['root','needed_argv','production_suite','version_binding_public','ordered_imports'],'files':files,'internal_symlinks':links,'unique_regular_inodes':len(nodes),'regular_allocated_bytes':sum(s.st_blocks*512 for s,c in nodes.values()),'last_link_allocated_bytes':sum(s.st_blocks*512 for s,c in nodes.values() if s.st_nlink==c),'pre':pre,'removed':False}
out.write_text(json.dumps(record,indent=2)+'\n')
assert not pre['incoming'] and not pre['processes'] and not pre['errors'],json.dumps(pre)
assert pointer.read_text().strip()==str(R)
# A second full guard immediately before unlink prevents stale audit selection.
second=guard();assert not second['incoming'] and not second['processes'] and not second['errors'],json.dumps(second)
shutil.rmtree(R);pointer.unlink();post=guard();record.update(removed=True,pre_immediate=second,post=post);out.write_text(json.dumps(record,indent=2)+'\n')
assert not post['incoming'] and not post['processes'] and not post['errors'],json.dumps(post)
print(json.dumps({k:record[k] for k in ['files','internal_symlinks','unique_regular_inodes','regular_allocated_bytes','last_link_allocated_bytes','removed']}))
