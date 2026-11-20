from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import hashlib,os,sys,json,subprocess,re
import argparse, tarfile
ap=argparse.ArgumentParser()
for arg in ('out','project','sdk'):
 ap.add_argument('--'+arg,type=Path,required=True)
args=ap.parse_args();here=Path(__file__).resolve().parent
w=args.out.resolve();w.mkdir(parents=True,exist_ok=False);src=w/'src';obj=w/'olean';logs=w/'logs'
for directory in (src,obj,logs):directory.mkdir()
with tarfile.open(here/'sources.tar.gz','r:gz') as archive:
 for member in archive.getmembers():
  assert Path(member.name).name==member.name and member.name.endswith('.lean') and member.isfile()
  (src/member.name).write_bytes(archive.extractfile(member).read())
pr=args.project.resolve();lib=pr/'.lake/build/lib/lean';cli=pr/'.lake/packages/Cli/.lake/build/lib/lean';sdk=args.sdk.resolve()
assert subprocess.check_output(['git','-C',pr,'rev-parse','HEAD'],text=True).strip()=='091820adeda7f4e1a5459ed698f1f4784e39a041'
e={k:os.environ[k] for k in ('PATH','HOME')};e['LEAN_PATH']=os.pathsep.join(map(str,(obj,lib,cli)))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def identify(p):
 for name,root in [('proof',obj),('product',lib),('cli',cli),('sdk',sdk/'lib/lean')]:
  if p.is_relative_to(root):return name+':'+p.relative_to(root).as_posix()
 raise ValueError(p)
ns={p.stem:p for p in src.glob('*.lean')};g={n:{k for line in f.read_text().splitlines() if line.startswith('import ') for k in line.split()[1:] if k in ns} for n,f in ns.items()}
targets={'CertifiedWitness'}
while True:
 t=targets|set().union(*(g[n] for n in targets))
 if t==targets:break
 targets=t
graph=TopologicalSorter({n:g[n] for n in targets});graph.prepare();donecache={};bad=set()
def run(n,deps):
 f=ns[n];record=logs/(n+'.json');inputkey={'source':sha(f),'project_source_cones':{d:donecache[d] for d in sorted(deps)}};key=hashlib.sha256(json.dumps(inputkey,sort_keys=True).encode()).hexdigest()
 cmd=[sdk/'bin/lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-j1'];imports={identify(Path(v)):sha(Path(v)) for v in subprocess.check_output([*cmd,'--deps',f.name],cwd=src,env=e,text=True).splitlines()}
 if record.exists():
  r=json.loads(record.read_text())
  if r['key']==key and r['bindings']==imports and r['olean']==sha(obj/(n+'.olean')):return key
 with (logs/(n+'.log')).open('w') as log:r=subprocess.run([*cmd,'-o',obj/(n+'.olean'),f.name],cwd=src,env=e,stdout=log,stderr=subprocess.STDOUT)
 if r.returncode:raise ValueError(n)
 record.write_text(json.dumps(dict(key=key,source=sha(f),olean=sha(obj/(n+'.olean')),bindings=imports),indent=2)+'\n');return key
with ThreadPoolExecutor(max_workers=4) as threads:
 jobs={}
 while graph.is_active():
  for n in graph.get_ready():
   if g[n]&bad:bad.add(n);graph.done(n);continue
   jobs[threads.submit(run,n,g[n])]=n
  if not jobs:continue
  ready,_=wait(jobs,return_when=FIRST_COMPLETED)
  for fut in ready:
   n=jobs.pop(fut)
   try:donecache[n]=fut.result()
   except Exception as ex:bad.add(n);print('error',n,repr(ex),flush=True)
   graph.done(n)
print('passed',len(donecache),'uncompiled',sorted(bad),flush=True)
sys.exit(bool(bad))
