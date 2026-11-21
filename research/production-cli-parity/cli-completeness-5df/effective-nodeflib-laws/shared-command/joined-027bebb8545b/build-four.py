from pathlib import Path
import os,json,gzip,hashlib,subprocess as sp,functools,shutil,time
D=Path(__file__).parent;R=Path(os.environ['PARITY_REPO']);P=R/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-912e9c71f';S=Path(os.environ['PROOF_SDK']);low=json.load(gzip.open(D/'lower.json.gz'));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();tables={n:json.load(gzip.open(P/n/'bindings.json.gz')) for n in ['cache','retry','public','provider']};done={};shared={};records={};actions={};
def deps(r):return r.get('direct',r.get('deps',{}))
def folder(f):return D/f/('work' if f=='provider' else 'joined')
def file(f,m,e):return folder(f)/Path(*m.split('.')).with_suffix(e)
def dep(f,m,e='.olean'):return D/'lower'/Path(*m.split('.')).with_suffix(e) if m in low else file(f,m,e)
@functools.lru_cache(None)
def ancestry(f,m):
 if m in low:return hashlib.sha256(json.dumps(low[m],sort_keys=True).encode()).hexdigest()
 r=tables[f][m];return hashlib.sha256(json.dumps([r['source'],[(k,ancestry(f,k)) for k in sorted(deps(r))]],sort_keys=True).encode()).hexdigest()
for f,t in tables.items():
 for m,r in t.items():
  if m in low:continue
  assert sha(file(f,m,'.lean'))==r['source'],(f,m)
print('ALL research sources verified unchanged',flush=True)
def go(f,m):
 if m in low or (f,m) in done:return
 r=tables[f][m]
 for k in deps(r):go(f,k)
 inputs={k:sha(dep(f,k)) for k in deps(r)};key=(m,r['source'],ancestry(f,m));w=folder(f);logs=D/f/'logs';logs.mkdir(exist_ok=True);target=file(f,m,'.olean');target.parent.mkdir(parents=True,exist_ok=True)
 if key in shared:
  prior,rec=shared[key]
  for e in rec['facets']:shutil.copyfile(file(prior,m,e),file(f,m,e))
  action='shared source/import ancestry'
 else:
  print('BUILD',f,m,flush=True);env=os.environ|{'PATH':str(S)+':'+os.environ['PATH'],'LEAN_PATH':str(w)+':'+str(D/'lower'),'PREFIX_INPUT':str(D/'public/original.elf')}
  cmd=[S/'lean','-s','131072','-DwarningAsError=true','-o',str(Path(*m.split('.')).with_suffix('.olean')),str(Path(*m.split('.')).with_suffix('.lean'))]
  with (logs/(m+'.log')).open('w') as log:p=sp.run(cmd,cwd=w,env=env,stdout=log,stderr=sp.STDOUT)
  if p.returncode:
   (D/'first-failure.json').write_text(json.dumps({'family':f,'module':m,'exit':p.returncode},indent=2)+'\n');print('FIRST FAILURE',f,m,flush=True);print((logs/(m+'.log')).read_text(),flush=True);raise SystemExit(p.returncode)
  action='fresh'
 text=file(f,m,'.lean').read_text().splitlines();rec={'source':r['source'],'facets':{e:sha(file(f,m,e)) for e in ['.olean','.olean.private','.olean.server','.ir'] if file(f,m,e).exists()},'direct':inputs,'physical':len(text),'nonblank':sum(bool(x.strip()) for x in text)}
 records[(f,m)]=rec;actions[(f,m)]=action;shared[key]=(f,rec);done[(f,m)]=True
 (logs/(m+'.done')).write_text(json.dumps(rec,sort_keys=True)+'\n')
for f,t in tables.items():
 for m in t:go(f,m)
 print('FAMILY COMPLETE',f,flush=True)
 (D/(f+'-fresh.json.gz')).write_bytes(gzip.compress(json.dumps({m:records[(f,m)] for m in t if m not in low},sort_keys=True).encode(),mtime=0))
print('ALL FOUR SOURCE GRAPHS COMPILED',len(shared),flush=True)
