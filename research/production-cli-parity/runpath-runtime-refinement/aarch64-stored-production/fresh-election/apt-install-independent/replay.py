#!/usr/bin/env python3
"""Fresh apt source qualification and loader lookup in unrelated install prefixes."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['apt','provider','candidate','upstream','tree','lake','original','loader','out']:
 p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args(); a=argparse.Namespace(**{k:v.resolve() for k,v in vars(a).items()}); a.out.mkdir(parents=True,exist_ok=False)
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
inputs={n:{'path':str(getattr(a,n).resolve()),'sha256':sha(getattr(a,n))} for n in ['apt','provider','candidate','upstream','lake','original','loader']}
logs=[]
def run(argv,label,cwd=None):
 env=os.environ.copy()
 for n in ['LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT']:env.pop(n,None)
 q=subprocess.run(list(map(str,argv)),cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=60)
 (a.out/(label+'.stdout')).write_bytes(q.stdout);(a.out/(label+'.stderr')).write_bytes(q.stderr)
 logs.append({'label':label,'argv':list(map(str,argv)),'cwd':str(cwd) if cwd else None,'exit':q.returncode,'stdout_sha256':hashlib.sha256(q.stdout).hexdigest(),'stderr_sha256':hashlib.sha256(q.stderr).hexdigest()})
 assert q.returncode==0,(label,q.returncode,q.stderr.decode(errors='replace'))
 return q.stdout.decode(errors='replace')
text='$ORIGIN/../lib';tagged=a.out/'tagged';src=a.out/'pathless';dst=a.out/'reinstalled';oracle=a.out/'upstream-reinstalled'
run([a.upstream,'--set-rpath',text,'--output',tagged,a.apt],'make-tagged')
run([a.upstream,'--remove-rpath','--output',src,tagged],'make-pathless')
run([a.candidate,'--set-rpath',text,'--output',dst,src],'candidate-set')
run([a.upstream,'--set-rpath',text,'--output',oracle,src],'upstream-set')
expected={'tagged':'80764c5760284c25989c7fa2e77ff5aad96e223cae324195ea051999e144cb0d','pathless':'4ba7da03ea279cbad9e1b623e2944076ca5713bf3e1deaa9a6fe6b874ecae98b','reinstalled':'144aa6c732b3c69dac38df5cdc8d1a1f77c41aa7b8c19b8643e40eff1c225592'}
for name,h in expected.items():assert sha(a.out/name)==h,(name,sha(a.out/name))
run([a.lake,'env','lean','--run',a.original,src,text],'original-source-witness',a.tree)
files={}
for label,f in [('original',a.apt),('pathless',src),('tagged',tagged),('reinstalled',dst),('oracle',oracle)]:
 prog=run(['readelf','-lW',f],label+'-programs'); dyn=run(['readelf','-dW',f],label+'-dynamic')
 interp=re.search(r'Requesting program interpreter: ([^\]]+)',prog)
 assert interp and Path(interp[1]).resolve()==a.loader.resolve(),(label,interp)
 files[label]={'sha256':sha(f),'size':f.stat().st_size,'interpreter':interp[1]}
 if label=='pathless':assert '(RUNPATH)' not in dyn and '(RPATH)' not in dyn
 if label in ['tagged','reinstalled','oracle']:assert text in dyn
prefixes=[a.out/'install-one',Path(tempfile.mkdtemp(prefix='apt-unrelated-install-'))];lookups=[]
for i,root in enumerate(prefixes):
 (root/'bin').mkdir(parents=True,exist_ok=True);(root/'lib').mkdir(exist_ok=True)
 for name,f in [('before',src),('after',dst),('oracle',oracle)]:shutil.copy2(f,root/'bin'/name)
 for present in [False,True]:
  provider=root/'lib/libapt-private.so.0.0'
  if present:shutil.copy2(a.provider,provider)
  else:assert not provider.exists()
  for name in ['before','after','oracle']:
   output=run([a.loader,'--list',root/'bin'/name],f'prefix{i}-{name}-private{int(present)}')
   match=re.search(r'libapt-private\.so\.0\.0 => (\S+)',output);assert match,output
   resolved=Path(match[1]).resolve();local=resolved==provider.resolve()
   assert local==(present and name!='before'),(root,name,present,resolved)
   lookups.append({'prefix':str(root),'file':name,'private_provider_present':present,'resolved':str(resolved),'local':local})
   assert sha(root/'bin'/name)==sha({'before':src,'after':dst,'oracle':oracle}[name])
for n,r in inputs.items():assert sha(getattr(a,n))==r['sha256'],n
old=src.read_bytes();new=dst.read_bytes();assert len(old)==len(new)
delta=[{'offset':i,'before':x,'after':y} for i,(x,y) in enumerate(zip(old,new)) if x!=y]
report={'status':'pass','scope':'finite fresh source witness and actual native glibc loader lookup, not full ABI or universal CLI refinement','request':text,'inputs':inputs,'files':files,'prefixes':list(map(str,prefixes)),'lookups':lookups,'candidate_byte_delta':delta,'commands':logs,'input_hashes_unchanged':True,'host_fallback_when_private_absent':True}
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':'pass','report':str(a.out/'report.json'),'lookups':len(lookups),'changed_bytes':len(delta)}))
