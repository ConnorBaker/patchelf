import hashlib, json, os, pathlib, runpy, subprocess as sp, tempfile
def execute(sdk,S,lower,source,U,files,timing=True):
 P=source.parent
 bench=runpy.run_path(str(P/'cases.py')); d=json.loads((bench['PARENT']['SCHEDULE'].parent/'installed-provider.json').read_text())['results']
 env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':lower}
 for k in ['LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG']:env.pop(k,None)
 def raw(f,*args,more={}):return sp.run([sdk/'lean','--run',source/f,*args],cwd=S,env=env|more,text=True,capture_output=True)
 def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
 def inspect(w):
  for n,t in [('29','value'),('same29','RIGIN'),('same30','RIGIN'),('new29','RIGIN'),('new30','RIGIN')]:
   v=raw('Exercise.lean','both','inspect',w/n,w/(n+'.edited'),t,'')
   assert v.returncode==0 and 'error' in v.stdout
   results['cpp'][n]=[sha(w/(n+'.edited')),v.stdout.strip()]
 def command(out,name,m,a,f,t,va='',more={}):
  dest=out/name;old=sha(f)
  if not name.startswith('fault-'):dest.write_bytes(b'untouched')
  r=raw('Exercise.lean',m,a,f,dest,t,va,more=more)
  assert old==sha(f)
  results['public'][name]=[r.returncode,r.stderr.strip(),sha(dest)]
  return r
 results={'cpp':{},'public':{},'inProcessNs':{}}
 with tempfile.TemporaryDirectory(dir=S) as tt:
  w=pathlib.Path(tt)
  for k,t,f in ([('prefix','A'*96,files/'prefix.so'),('z','$ORIGIN/new',pathlib.Path(d['original']['registered'])/'libz.so.1')] if timing else []):
   r=raw('Benchmark.lean',f,w/'speedout',t,'5');assert r.returncode==0,(r.stdout,r.stderr)
   samples={q:[int(line.split()[1]) for line in r.stdout.splitlines() if line.startswith(q+' ')] for q in ['true','false']}
   results['inProcessNs'][k]=samples
  for va in ['580','631','']:
   for m in ['plain','observed','both','offer']:
    a='offer' if m=='offer' else 'bare';command(w,'prefix-'+m+'-'+va,m,a,files/'prefix.so','A'*96,va)
  for a in ['bare','noclobber']:
   for m in ['plain','observed','both']:
    command(w,'two-'+m+'-'+a,m,a,files/'pkg/main.so','sampled')
  fake=w/'chmod'; log=w/'chmod.log'
  fake.write_text('#!/usr/bin/env python3\nimport hashlib,os,sys\nfrom pathlib import Path\np=Path(sys.argv[-1]);open(os.environ["REC"],"a").write(hashlib.sha256(p.read_bytes()).hexdigest()+"\\n");p.write_bytes(b"after chmod");sys.exit(79)\n')
  fake.chmod(0o755)
  results['fault']={}
  for va in ['580','631']:
   before=log.read_text().splitlines() if log.exists() else []
   r=command(w,'fault-'+va,'both','bare',files/'prefix.so','A'*96,va,{'PATH':str(w)+':'+env['PATH'],'REC':str(log)})
   seen=log.read_text().splitlines()[len(before):]
   assert len(seen)==1 and r.returncode==1 and (w/('fault-'+va)).read_bytes()==b'after chmod'
   assert seen==[results['public']['prefix-both-'+va][-1]]
   results['fault'][va]=seen[0]
   results['public']['fault-'+va][1]='chmod failure' if 'chmod' in r.stderr else r.stderr
  runpy.run_path(str(P/'upstream-pools/replay.py'))['execute'](U,inspect)
 return results
