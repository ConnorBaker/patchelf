from pathlib import Path
import os,json,gzip,hashlib,subprocess as sp,graphlib,concurrent.futures as cf,shutil,threading,functools
D=Path(__file__).parent;L=D/'lower';S=Path(os.environ['PROOF_SDK']);low=json.load(gzip.open(D/'lower.json.gz'));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();families={n:json.load(gzip.open(D/n/'bindings.json.gz')) for n in ['public','cache','retry']};todo={(n,k) for n,a in families.items() for k in a if k not in low};lock=threading.Lock();pooldone={};records={};actions={}
def deps(r):return r.get('direct',r.get('deps'))
@functools.lru_cache(None)
def ancestry(n,k):
 r=low[k] if k in low else families[n][k]
 return hashlib.sha256(json.dumps([r['source'],r.get('facets',{}) if k in low else {},[(d,ancestry(n,d)) for d in sorted(deps(r))]],sort_keys=True).encode()).hexdigest()
def path(n,k,ex):return D/n/'joined'/(k.replace('.','/')+ex)
def depfile(n,k):return (L/(k.replace('.','/')+'.olean')) if k in low else path(n,k,'.olean')
def build(node):
 n,k=node;q=D/n;w=q/'joined';log=q/'logs';log.mkdir(exist_ok=True);f=path(n,k,'.lean');expected=families[n][k];h=sha(f);assert h==expected['source'],(node,'source',h,expected['source']);dr={d:sha(depfile(n,d)) for d in deps(expected)};key=(k,h,tuple(sorted(dr.items())),ancestry(n,k));stamp=log/(k+'.done')
 if stamp.exists() and (r:=json.load(open(stamp)))['source']==h and r['deps']==dr and all(path(n,k,e).exists() and sha(path(n,k,e))==v for e,v in r['facets'].items()):
  records[node]=r;actions[node]='already strict';return True
 with lock:reuse=pooldone.get(key)
 if reuse:
  other,r=reuse
  for ex,v in r['facets'].items():shutil.copyfile(path(other,k,ex),path(n,k,ex))
  actions[node]='shared exact ancestry'
 else:
  env=dict(os.environ,LEAN_PATH=str(w)+':'+str(L),PATH=str(S)+':'+os.environ['PATH'],PREFIX_INPUT=str(D/'public/original.elf'))
  for ex in ['.olean','.olean.private','.olean.server','.ir']:path(n,k,ex).unlink(missing_ok=True)
  p=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',k.replace('.','/')+'.olean',k.replace('.','/')+'.lean'],cwd=w,env=env,stdout=sp.PIPE,stderr=sp.STDOUT);(log/(k+'.log')).write_bytes(p.stdout)
  if p.returncode:print('FAIL',n,k,flush=True);return False
  r={'source':h,'deps':dr,'facets':{e:sha(path(n,k,e)) for e in ['.olean','.olean.private','.olean.server','.ir'] if path(n,k,e).exists()}}
  actions[node]='strict'
 with lock:pooldone[key]=(n,r)
 records[node]=r;stamp.write_text(json.dumps(r));return True
# Reuse a completed leaf only with equal complete transitive source/binding ancestry.
for nn, aa in families.items():
 for kk in aa:
  if kk in low:continue
  st=D/nn/'logs'/(kk+'.done')
  if not st.exists():continue
  rr=json.load(open(st))
  if rr['source']!=sha(path(nn,kk,'.lean')):continue
  if not all(depfile(nn,d).exists() and sha(depfile(nn,d))==v for d,v in rr['deps'].items()):continue
  if not all(path(nn,kk,e).exists() and sha(path(nn,kk,e))==v for e,v in rr['facets'].items()):continue
  pooldone[(kk,rr['source'],tuple(sorted(rr['deps'].items())),ancestry(nn,kk))]=(nn,rr)
g={node:{(node[0],k) for k in deps(families[node[0]][node[1]]) if k not in low} for node in todo};order=graphlib.TopologicalSorter(g);order.prepare();pending={};failed=set();blocked=set()
with cf.ThreadPoolExecutor(max_workers=4) as pool:
 while order.is_active():
  for node in order.get_ready():
   if g[node]&(failed|blocked):blocked.add(node);order.done(node)
   else:pending[pool.submit(build,node)]=node
  if pending:
   for f in cf.wait(pending,return_when=cf.FIRST_COMPLETED)[0]:
    node=pending.pop(f)
    if not f.result():failed.add(node)
    order.done(node)
r={'failed':sorted(failed),'blocked':sorted(blocked),'actions':{n:{k:actions[(n,k)] for nn,k in sorted(actions) if nn==n} for n in families}};(D/'build-result.json').write_text(json.dumps(r,indent=2)+'\n');print('DONE',len(todo),'failed',sorted(failed),'blocked',len(blocked),flush=True)
