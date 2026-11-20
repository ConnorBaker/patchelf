"""Replay the actual adaptive full-profile public sequence on explicit immutable fixtures."""
import pathlib,json,subprocess,os,time,hashlib,argparse
p=argparse.ArgumentParser(description=__doc__)
for name in ['lake','mathlib','imports','sources','fixtures','cases','out']:p.add_argument('--'+name,type=pathlib.Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False);env={k:os.environ[k] for k in ('HOME','PATH') if k in os.environ};env['LEAN_PATH']=str(a.imports.resolve());sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();before={p.name:sha(p) for p in a.imports.glob('*.olean')};results=[]
def call(module,args,label):
 cmd=[str(a.lake.resolve()),'env','lean','--run',str((a.sources/(module+'.lean')).resolve()),*map(str,args)];start=time.monotonic();r=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=120);(a.out/(label+'.log')).write_text(r.stdout+r.stderr);return {'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'seconds':time.monotonic()-start}
for c in json.loads(a.cases.read_text())[:11]:
 name=c['case'];src=(a.fixtures/c['fixture']).resolve();assert sha(src)==c['sha256'];mid=a.out/(name+'.middle');end=a.out/(name+'.removed');sentinel=b'full sequence writes only after both certified operations succeed\n';mid.write_bytes(sentinel);end.write_bytes(sentinel);r=call('AdaptivePackagingMain',[src,c['text'],mid,end],name);expect=c['accept'] or name in ['glibc-alias-fresh','short-fresh'];r.update(case=name,source_sha256=c['sha256'],request_text=c['text'],expect_accept=expect,middle_sha256=sha(mid),output_sha256=sha(end));assert sha(src)==c['sha256'];assert (r['exit']==0)==expect,r
 if expect:
  reread=call('PackagingObservationMain',['compare',src,mid,end,c['text']],name+'-reread');assert reread['exit']==0,reread;r['actual_reread']=reread
  if c['accept']:
   r['old_admitted_byte_exact']=sha(mid)==c['author_middle_sha256'] and sha(end)==c['author_output_sha256'];assert r['old_admitted_byte_exact'],r
  if name in ['apt','bluetooth','glibc-alias-fresh','glibc-alias-stored','short-fresh']:
   witness=call('AdaptiveUsefulMain',[src,c['text']],name+'-literal');assert witness['exit']==0,witness;r['literal_actual_Useful']=witness
 else:assert mid.read_bytes()==end.read_bytes()==sentinel
 results.append(r);(a.out/'report.json').write_text(json.dumps(results,indent=2)+'\n');print(name,r['exit'],r['stdout'].strip(),flush=True)
assert before=={p.name:sha(p) for p in a.imports.glob('*.olean')};(a.out/'artifact-stability.json').write_text(json.dumps({'selected':len(before),'unchanged':True})+'\n')
