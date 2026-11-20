"""Replay the actual fixed-origin strong public sequence using explicit inputs."""
import argparse,hashlib,json,os,signal,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['lake','mathlib','imports','sources','fixtures','cases','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ};env['LEAN_PATH']=str(a.imports.resolve())
cases=json.loads(a.cases.read_text());records=[]
before={p.name:sha(p) for p in a.imports.glob('*.olean')}
def call(module,args,label):
 cmd=[str(a.lake.resolve()),'env','lean','--run',str((a.sources/(module+'.lean')).resolve()),*map(str,args)]
 start=time.monotonic();q=subprocess.Popen(cmd,env=env,cwd=a.mathlib,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
 try:out,_=q.communicate(timeout=90);timed=False
 except subprocess.TimeoutExpired:os.killpg(q.pid,signal.SIGKILL);out,_=q.communicate();timed=True
 (a.out/(label+'.log')).write_text(out)
 return {'command':cmd,'exit':q.returncode,'timeout':timed,'seconds':time.monotonic()-start,'diagnostic':out}
for c in cases:
 name=c['case'];source=(a.fixtures/c['fixture']).resolve();assert sha(source)==c['sha256']
 mid=(a.out/(name+'.middle')).resolve();end=(a.out/(name+'.removed')).resolve();assert source!=mid and source!=end and mid!=end
 sentinel=b'full sequence writes only after both certified operations succeed\n'
 for target in [mid,end]:target.write_bytes(sentinel)
 r=call('PackagingRunpathMain',[source,c['text'],mid,end],name)
 r.update(case=name,source_sha256=c['sha256'],request_utf8_hex=c['text'].encode().hex(),expected_accept=c['accept'],middle_sha256=sha(mid),output_sha256=sha(end));assert sha(source)==c['sha256']
 assert not r['timeout'] and ((r['exit']==0)==c['accept']),r
 if c['accept']:
  checked=call('PackagingObservationMain',['compare',source,mid,end,c['text']],name+'-reads');r['actual_reread']=checked;assert checked['exit']==0,checked
  if '.pool' in r['diagnostic']:
   separate=a.out/(name+'.pool');trace=call('PackagingObservationMain',['pool',source,c['text'],separate],name+'-pool');r['pool_control']=trace;assert trace['exit']==0 and separate.read_bytes()==mid.read_bytes(),trace
 else:assert mid.read_bytes()==end.read_bytes()==sentinel
 if 'author_exit' in c:
  r['matches_author']=(r['exit']==c['author_exit'] and r['middle_sha256']==c['author_middle_sha256'] and r['output_sha256']==c['author_output_sha256'] and r['diagnostic']==c['author_diagnostic']);assert r['matches_author'],r
 r['pass']=True;records.append(r);(a.out/'report.json').write_text(json.dumps(records,indent=2)+'\n');print(json.dumps({'case':name,'pass':True,'placement':r['diagnostic'].strip(),'policy':r.get('pool_control',{}).get('diagnostic','').strip()}),flush=True)
assert before=={p.name:sha(p) for p in a.imports.glob('*.olean')}
(a.out/'artifact-stability.json').write_text(json.dumps({'modules':len(before),'all_unchanged':True},indent=2)+'\n')
