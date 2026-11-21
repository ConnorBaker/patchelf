import gzip,json,hashlib,os,subprocess
from pathlib import Path
D=Path(__file__).resolve().parent;P=D.parent/'role-transport';SDK=Path('/tmp/patchelf-lean-toolchains/lean-4.29.1-linux_aarch64/bin')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ledger=json.load(gzip.open(P/'packet/bindings.json.gz'))
search=[D/'lib',P,P/'lib'];env=dict(os.environ,LEAN_PATH=':'.join(map(str,search)),PATH=str(SDK)+':'+os.environ['PATH'])
new=['DirectorySource','CacheDirectoryModel','NoteCongr','NoteSafe','NoteResources','NameResources','CacheFreeSource','CacheAfterSource','NoteCollection','RetainedNoteSource','BothGuards','EraseAfterSource','DependencyRows','DependencyDirect','RolePrimary','Primary','FilePrefix','PublicationSuffix','WriteSuffix','OrdinaryCacheSource']
sdk={}
for n in new:
 s=D/'source'/f'{n}.lean';r=subprocess.run([str(SDK/'lean'),'--deps',str(s)],env=env,cwd=D/'source',capture_output=True,text=True,check=True)
 deps={}
 for line in r.stdout.splitlines():
  p=Path(line)
  for q in sorted(search,key=lambda p:len(str(p)),reverse=True):
   try:name='.'.join(p.relative_to(q).with_suffix('').parts);break
   except ValueError:continue
  else:sdk[str(p)]=sha(p);continue
  deps[name]=sha(p)
 ledger[n]={'source':sha(s),'artifact':sha(D/'lib'/f'{n}.olean'),'physical':len(s.read_text().splitlines()),'deps':deps}
def resolve(n):
 for q in search:
  p=q.joinpath(*n.split('.')).with_suffix('.olean')
  if p.is_file():return p
 raise Exception(n)
def visit(n,seen):
 if n in seen:return
 seen.add(n);r=ledger[n];assert sha(resolve(n))==r['artifact'],('artifact',n)
 for dep,h in r['deps'].items():
  assert sha(resolve(dep))==h,('binding',n,dep)
  visit(dep,seen)
for root in ['EraseAfterSource','OrdinaryCacheSource']:
 seen=set();visit(root,seen);data={n:ledger[n]for n in sorted(seen)}
 with gzip.GzipFile(filename=str(D/(root+'-bindings.json.gz')),mode='wb',mtime=0)as f:f.write(json.dumps(data,sort_keys=True).encode())
 print(root,len(seen),sum(x['physical']for x in data.values()),sum(len(x['deps'])for x in data.values()),'new',sum(n in new for n in seen),sum(ledger[n]['physical']for n in seen if n in new),flush=True)
 r=subprocess.run([str(SDK/'leanchecker'),root],env=env,capture_output=True,text=True)
 (D/(root+'-kernel.log')).write_text(r.stdout+r.stderr);assert r.returncode==0,(root,r.returncode,r.stdout,r.stderr)
 print(root,'kernel PASS',flush=True)
(D/'public-sdk-bindings.json').write_text(json.dumps(sdk,sort_keys=True,indent=2)+'\n')
