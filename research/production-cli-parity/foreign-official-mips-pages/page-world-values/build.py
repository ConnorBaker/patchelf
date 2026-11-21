import concurrent.futures as F,sys,os,json,subprocess as sp,gzip,hashlib,threading
from pathlib import Path as P
w=P(sys.argv[1]).resolve();repo=P(sys.argv[2]).resolve();base=P(sys.argv[3]).resolve();roster=json.loads(P(sys.argv[4]).read_bytes());r={n:{'imports':{k:roster[k]['baseArtifact'] for k in row['imports'] if k.startswith('Patchelf.')},'artifact':row['baseArtifact'],'source':row['source']} for n,row in roster.items() if n.startswith('Patchelf.')};sdk=P(sys.argv[5]).resolve();rev='1f7b21e5994aea633994f1fecd1ccd383f44e38b'
g=lambda *a,env=None:sp.check_output(['git','-C',repo,*a],env=env)
H=lambda x:hashlib.sha256(x).hexdigest()
deps={}
def ancestors(n):
 if n not in deps:deps[n]={n}.union(*(ancestors(k) for k in r[n]['imports']))
 return deps[n]
nodes=ancestors('Patchelf.Elf.ClassPathSlot');prior={};raws={};patch={};bpath=w/'changes.index';env=dict(os.environ,GIT_INDEX_FILE=str(bpath))
g('read-tree',rev,env=env);g('apply','--cached',str(w/'proposal.patch'),env=env)
for n in nodes:
 p=n.replace('.','/');name='lean/'+p+'.lean'
 prior[n]=g('show','67896975:'+name);raws[n]=g('show',rev+':'+name);patch[n]=g('show',':'+name,env=env)
 assert H((base/(p+'.olean')).read_bytes())==r[n]['artifact'],n
 if n not in ('Patchelf.Elf.ClassPathSlot','Patchelf.Elf.ClassPlacement'):assert H(prior[n])==r[n]['source'],n
 for i,x in r[n]['imports'].items():assert r[i]['artifact']==x,(n,i)
print('verified all',len(nodes),'original source/artifact cones and project edges',flush=True)
rows={}; paths={}
for tag,sources,parents in [('original',raws,[base]),('candidate',patch,[w/'original/lib',base])]:
 root=w/tag;lib=root/'lib';ss=root/'src';lib.mkdir(parents=True,exist_ok=True)
 changed={n for n in nodes if sources[n]!=(prior if tag=='original' else raws)[n]}
 affected={n for n in nodes if deps[n]&changed}
 manifest={};boundpaths={}
 def build(n):
  p=n.replace('.','/');a=lib/(p+'.olean');s=ss/(p+'.lean');a.parent.mkdir(parents=True,exist_ok=True);s.parent.mkdir(parents=True,exist_ok=True);s.write_bytes(sources[n])
  env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,[lib]+parents)))
  with (root/(n+'.log')).open('w') as log:
   result=sp.run([sdk/'lean','--root',ss,'-DwarningAsError=true','-o',a,s],env=env,stdout=log,stderr=sp.STDOUT);assert result.returncode==0,(tag,n)
  actual=[P(i) for i in sp.check_output([sdk/'lean','--deps',s],env=env,text=True).splitlines() if '/Patchelf/' in i]
  assert sorted(i.resolve() for i in actual)==sorted(boundpaths[i].resolve() for i in r[n]['imports']),(n,actual)
  return a
 for n in nodes-affected:
  a=paths.get(n,base/(n.replace('.','/')+'.olean'));boundpaths[n]=a
  rel=n.replace('.','/');(lib/rel).parent.mkdir(parents=True,exist_ok=True)
  for ext in ('.ir','.olean','.olean.private','.olean.server'):
   donor=a.with_suffix(ext);t=lib/(rel+ext)
   if donor.exists() and not t.exists():t.symlink_to(donor)
 with F.ThreadPoolExecutor(max_workers=4) as ex:
  done=nodes-affected;pending=set(affected);running={}
  while pending or running:
   for n in sorted(pending.copy()):
    if set(r[n]['imports'])<=done:running[ex.submit(build,n)]=n;pending.remove(n)
   for fut in F.wait(running,return_when=F.FIRST_COMPLETED)[0]:
    n=running.pop(fut);boundpaths[n]=fut.result();done.add(n);print(tag,n,flush=True)
 for n in nodes:manifest[n]={'source':H(sources[n]),'olean':H(boundpaths[n].read_bytes()),'imports':{k:H(boundpaths[k].read_bytes()) for k in r[n]['imports']}}
 rows[tag]={'fresh':sorted(affected),'modules':manifest};paths=boundpaths
(w/'product-bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
