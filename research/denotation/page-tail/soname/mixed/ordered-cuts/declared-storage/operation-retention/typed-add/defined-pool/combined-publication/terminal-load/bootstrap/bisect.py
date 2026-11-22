import gzip,hashlib,os,subprocess as sp,json,sys
from pathlib import Path
w,repo,r,sdk=map(lambda p:Path(p).resolve(),sys.argv[1:]);env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ.get('PATH',''))
sha=lambda b:hashlib.sha256(b).hexdigest()
roster=json.load(gzip.open(r/'original-resources/inputs.json.gz'))['modules']
parent=json.loads((r/'combined-publication/bindings.json').read_bytes())
for n,row in parent['changed'].items():roster[n]=dict(source=row['source'],direct=row['imports'],facets=row['facets'])
roots={'a98d3657d':(w/'base',roster)}
for n,row in roster.items():
 f=n.replace('.','/')
 for ext,h in row['facets'].items():assert sha((w/'base'/(f+ext)).read_bytes())==h
def git(ref,path):return sp.check_output(['git','-C',repo,'show',ref+':lean/'+path],stderr=sp.DEVNULL)
def public(name,lower,observations):
 out=w/(name+'.command');out.write_bytes(b'SENT');p=sp.run([sdk/'lean','--run',w/'MainOnly.lean','--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out,w/'orig'],env=dict(env,LEAN_PATH=str(lower)),capture_output=True,text=True);row={'exit':p.returncode,'error':p.stderr.strip(),'sha':sha(out.read_bytes()),'sentinel':out.read_bytes()==b'SENT'}
 observations[name]=row;print(name,row,flush=True)
 (w/'bisect.json').write_text(json.dumps(observations,indent=2))
(w/'MainOnly.lean').write_text('import Patchelf.Main\n')
obs={};public('a98d3657d',w/'base',obs)
def advance(base,name):
 prev,lower=roots[base];root=w/name;dest=root/'lib';src=root/'src';dest.mkdir(parents=True);src.mkdir()
 newfile='Patchelf.Elf.RebackPath';mods=dict(lower)
 present=sp.run(['git','-C',repo,'cat-file','-e',name+':lean/Patchelf/Elf/RebackPath.lean'],capture_output=True).returncode==0
 if present and newfile not in mods:mods[newfile]={'source':None,'direct':['Patchelf.Elf.InitialLoadTail'],'facets':{}}
 new={};changed=set()
 for n,row in mods.items():
  f=n.replace('.','/')+'.lean'
  if n.startswith('Patchelf.'):
   b=git(name,f)
   if sha(b)!=row['source']:changed.add(n)
   new[n]=b
 affected=set(changed)
 while True:
  more={n for n,row in mods.items() if affected.intersection(row['direct'])}
  if more<=affected:break
  affected.update(more)
 for n,row in mods.items():
  f=n.replace('.','/')
  if n in affected: continue
  for ext,h in row['facets'].items():
   d=dest/(f+ext);d.parent.mkdir(exist_ok=True,parents=True);os.link(prev/(f+ext),d)
 (root/'version').write_bytes(sp.check_output(['git','-C',repo,'show',name+':version']))
 remaining=set(affected);ev=dict(env,LEAN_PATH=str(dest))
 while remaining:
  ready=sorted(n for n in remaining if not (set(mods[n]['direct']) & remaining) and not (n=='Patchelf.CLI.Flags' and newfile in remaining))
  assert ready
  for n in ready:
   f=n.replace('.','/');a=src/(f+'.lean');a.parent.mkdir(exist_ok=True,parents=True);a.write_bytes(new[n]);o=dest/(f+'.olean');o.parent.mkdir(exist_ok=True,parents=True)
   sp.run([sdk/'lean','-DwarningAsError=true','-o',o,f+'.lean'],cwd=src,env=ev,check=True)
   deps=sp.check_output([sdk/'lean','--deps',f+'.lean'],cwd=src,env=ev,text=True).splitlines()
   di=sorted('.'.join(Path(t).relative_to(dest).with_suffix('').parts) for t in deps if Path(t).is_relative_to(dest))
   mods[n]=dict(source=sha(new[n]),direct=di,facets={e:sha((dest/(f+e)).read_bytes()) for e in ['.olean','.olean.private','.olean.server','.ir']})
   remaining.remove(n)
 roots[name]=(dest,mods);(root/'changes.json').write_text(json.dumps({n:mods[n] for n in sorted(affected)}))
 print('compiled',name,len(affected),flush=True);public(name,dest,obs)
for prior,name in [('a98d3657d','2607c42f2'),('a98d3657d','7a42dc63f'),('2607c42f2','e3ba641fd'),('e3ba641fd','b7d5e0253'),('b7d5e0253','d632ecd59'),('d632ecd59','dc100e970')]:advance(prior,name)
