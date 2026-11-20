import concurrent.futures,hashlib,json,os,re,sys,subprocess,shutil
from pathlib import Path
D=Path(__file__).resolve().parent
P=Path(sys.argv[1]).resolve()
sdk=Path(sys.argv[2]).resolve()
native=Path(sys.argv[3]).resolve()
dirs=[Path(x) for x in sys.argv[4:]]
env=dict(os.environ, PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=":".join(str(p) for p in [D/"imports",P/".lake/build/lib/lean",P/".lake/packages/Cli/.lake/build/lib/lean"]))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(args):return subprocess.run(args,cwd=D/"src",env=env,capture_output=True,text=True)
def imps(p):return {i for line in p.read_text().splitlines() if re.match(r'^(?:public )?import ',line) for i in line.split()[1:] if not i.startswith(('Patchelf.','Init.','Lean.')) and i not in ('import','all','Patchelf','Lean')}
pins=json.loads((D/"selected.json").read_text())
files={}
def add(m):
 if m not in files:
  f=next((dd/(m+'.lean') for dd in dirs if (dd/(m+'.lean')).is_file() and sha(dd/(m+'.lean'))==pins[m]['source']),None)
  if f is None: raise RuntimeError('missing exact selected source for '+m)
  dst=D/'src'/f.name
  shutil.copyfile(f,dst);files[m]=dict(source=sha(dst),requires=sorted(imps(dst)))
  for dep in files[m]['requires']:add(dep)
add('Certify')
assert files==pins
(D/'sources.json').write_text(json.dumps(files,indent=2))
def compile(m):
 p=D/'imports'/(m+'.olean');r=run([sdk/'bin/lean','-DmaxHeartbeats=200000','-DwarningAsError=true','-o',p,m+'.lean'])
 (D/'log'/(m+'.log')).write_text(r.stdout+r.stderr)
 if r.returncode:raise RuntimeError(m+': '+(r.stdout+r.stderr)[:700])
 return sha(p)
left=set(files);done={}
while left:
 ready=sorted(m for m in left if set(files[m]['requires'])<=done.keys())
 assert ready
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:done.update(zip(ready,pool.map(compile,ready)))
 left-=set(ready);print('built',','.join(ready),flush=True)
records={}
for m,info in files.items():
 seen=set()
 def bind(x):
  for a in files[x]['requires']:
   if a not in seen:
    seen.add(a);bind(a)
 bind(m)
 records[m]=dict(**info,artifact=done[m],transitive={a:done[a] for a in sorted(seen)})
(D/'fresh.json').write_text(json.dumps(dict(sdk=run([sdk/'bin/lean','--version']).stdout.strip(),product=subprocess.check_output(['git','-C',str(P),'rev-parse','HEAD'],text=True).strip(),native=sha(native),research=records),indent=2))
