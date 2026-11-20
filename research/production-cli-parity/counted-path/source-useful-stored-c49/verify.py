"""Recompile research and bind all production dependencies to a supplied frozen c49 build."""
import argparse,concurrent.futures,hashlib,json,os,re,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser()
for n in ('sdk','production','research','work'):
 p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();root=a.work.resolve();root.mkdir(exist_ok=False,parents=True)
source=a.research.resolve();prod=a.production.resolve();sdk=a.sdk.resolve()
cli=prod/'.lake/packages/Cli';lib=root/'lib';lib.mkdir();prodlib=prod/'.lake/build/lib/lean';clilib=cli/'.lake/build/lib/lean';logs=root/'logs';logs.mkdir()
d={}
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def lookup(n):
 rel=Path(*n.split('.')).with_suffix('.lean')
 for owner,base in [('research',source),('production',prod),('Cli',cli)]:
  if (base/rel).is_file():return owner,base/rel
 return 'SDK',sdk/'src/lean'/rel
def visit(n):
 if n in d:return
 owner,f=lookup(n);data=f.read_bytes();lines=data.decode().splitlines();deps=[]
 for ln in lines:
  t=re.match(r'^(?:public |private |meta )*import (?:all )?([\w.]+)\s*(?:--.*)?$',ln)
  if t and lookup(t[1])[0]!='SDK' and t[1] not in deps:deps.append(t[1])
 d[n]=dict(owner=owner,source=sha(f),physical=len(lines),nonblank=sum(bool(s.strip()) for s in lines),dependencies=deps)
 for i in deps:visit(i)
visit('Public'); visit('Check');visit('Profile')
research={n for n,v in d.items() if v['owner']=='research'}
for base in (prodlib,clilib):
 for x in base.rglob('*'):
  if x.is_dir():continue
  rel=x.relative_to(base)
  if str(rel).split('.')[0].replace('/','.') in research: continue
  y=lib/rel;y.parent.mkdir(exist_ok=True,parents=True)
  if not y.exists() and not y.is_symlink():y.symlink_to(x)
env=dict(os.environ,LEAN_PATH=str(lib)); lean=sdk/'bin/lean'
def job(n):
 row=d[n];owner,src=lookup(n);loc=lib.joinpath(*n.split('.')).with_suffix('.olean');loc.parent.mkdir(exist_ok=True,parents=True)
 if owner=='research':
  assert not loc.is_symlink()
  r=subprocess.run([lean,'-j1','-DwarningAsError=true','-o',loc,src.relative_to(source)],cwd=source,env=env,capture_output=True,text=True)
  (logs/(n+'.log')).write_text(r.stdout+r.stderr)
  if r.returncode or 'sorryAx' in r.stdout:raise ValueError(n+' '+r.stdout+r.stderr)
 deps=subprocess.run([lean,'--deps',src],env=env,capture_output=True,text=True,check=True).stdout.splitlines()
 non=[];std=[]
 for x in map(Path,deps):
  if x.is_relative_to(lib): non.append(str(x.relative_to(lib).with_suffix('')).replace('/','.'))
  else: std.append(str(x.relative_to(sdk/'lib/lean').with_suffix('')).replace('/','.'))
 assert set(non)==set(row['dependencies']),(n,set(row['dependencies'])-set(non),set(non)-set(row['dependencies']))
 row['sdk']=std;row['olean']=sha(loc)
 print(owner,n,flush=True)
done=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
 while len(done)<len(d):
  ready=[n for n,v in d.items() if n not in done and set(v['dependencies'])<=done];assert ready
  list(ex.map(job,ready));done.update(ready)
def cone(n):
 seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k in seen:continue
  seen.add(k);todo.extend(d[k]['dependencies'])
 return {g:{'modules':len(v),'physical':sum(x['physical'] for x in v),'nonblank':sum(x['nonblank'] for x in v)} for g in ['research','production','Cli'] if (v:=[d[k] for k in seen if d[k]['owner']==g])}
result={'compiler':sha(lean),'compilerVersion':subprocess.check_output([lean,'--version'],text=True).strip(),'modules':d,'endpoints':{n:cone(n) for n in ['Public','Check','Profile']}}
(root/'bindings.json').write_text(json.dumps(result,indent=2)+'\n')
print(result['endpoints'],flush=True)
