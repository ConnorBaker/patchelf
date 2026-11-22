"""Bounded project-owned incoming-hop/process guard; no environment capture."""
from pathlib import Path
import os,json,re,sys
TARGET=Path('/tmp/patchelf-repair-evidence-native-w_stncur');TARGETS=[Path(x)for x in json.loads((Path(__file__).parent/'ephemeral-cleanup-targets.json').read_text())['targets']];PREFIXES=list(map(str,TARGETS))
def hits(value):return any(value==q or value.startswith(q+'/')for q in PREFIXES)
def mentions(data):return any(q.encode()in data for q in PREFIXES)
roots=[Path('/dev/shm')]
pat=re.compile(r'^(patchelf|i386|mips|aarch64|needed|remove|onepool|conda-pool|lean-elf|force-pool)')
roots += [p for p in Path('/tmp').iterdir() if p.is_dir() and not p.is_symlink() and pat.match(p.name)]
roots += [Path.home()/'Packages'/p for p in ['patchelf','patchelf-lean-rebased','patchelf-lean-audit']]
roots += [Path.home()/'.cache/patchelf-research']
roots=list(dict.fromkeys(p for p in roots if p.exists()))
incoming=[];n=0
for root in roots:
 for parent,dirs,files in os.walk(root,followlinks=False):
  if Path(parent)in TARGETS:dirs[:]=[];continue
  dirs[:]=[d for d in dirs if not (d=='objects' and '.git' in Path(parent).parts)]
  for name in dirs+files:
   p=Path(parent)/name
   if not p.is_symlink():continue
   n+=1
   try:
    raw=os.readlink(p);resolved=str(p.resolve(strict=False))
    if hits(resolved) or any(q in raw for q in PREFIXES):incoming.append(str(p))
   except (OSError,RuntimeError):pass
# Registered pointers are small current/custody markers only; historical evidence text is not a live lease.
pointers=[]
for root in [Path('/tmp'),Path('/dev/shm')]:
 for p in root.iterdir():
  if ('current' not in p.name and 'custody' not in p.name) or not p.is_file() or p.is_symlink():continue
  try:
   if p.stat().st_size<65536 and mentions(p.read_bytes()):pointers.append(str(p))
  except OSError:pass
ancestors=set();pid=os.getpid()
while pid>1:
 ancestors.add(pid)
 try:pid=int(Path(f'/proc/{pid}/stat').read_text().split(') ',1)[1].split()[1])
 except (OSError,ValueError,IndexError):break
active=[];denied=0
for proc in Path('/proc').iterdir():
 if not proc.name.isdigit() or int(proc.name) in ancestors:continue
 try:
  for p in [proc/'cwd',proc/'exe',*(proc/'fd').iterdir()]:
   try:
    v=os.readlink(p)
    if hits(v):active.append({'pid':proc.name,'kind':p.name})
   except OSError:pass
  for kind in ['cmdline','maps']:
   try:
    if mentions((proc/kind).read_bytes()):active.append({'pid':proc.name,'kind':kind})
   except (OSError,PermissionError):pass
 except PermissionError:denied+=1
 except FileNotFoundError:pass
result={'scope':'registered project-related temp roots, /dev/shm, three project workspaces, relevant patchelf-research cache; unrelated tmp/Nix builds excluded; symlinks resolved through intermediate hops','roots':list(map(str,roots)),'symlinksChecked':n,'incoming':incoming,'pointers':pointers,'active':active,'inaccessibleProcessFDDirectories':denied}
print(json.dumps(result,indent=2))
if incoming or pointers or active:sys.exit(1)
