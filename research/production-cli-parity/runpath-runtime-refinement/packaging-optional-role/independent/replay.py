"""Replay the exact independent24 without constructing ELF bytes or running ELF."""
import argparse,concurrent.futures,gzip,hashlib,json,os,pathlib,subprocess,time
P=pathlib.Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('lake','mathlib','imports','sources','compact-cases','role-cases','out'):p.add_argument('--'+k,type=P,required=True)
p.add_argument('--only',help='one case for a bounded smoke; default all24')
a=p.parse_args();here=P(__file__).resolve().parent;out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
roster=json.loads(gzip.decompress((here.parent/'sources.json.gz').read_bytes()))
for n,e in roster.items():
 assert sha(a.sources/(n+'.lean'))==e['source'],('source',n)
 assert sha(a.imports/(n+'.olean'))==e['artifact'],('artifact',n)
env={k:os.environ[k]for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR')if k in os.environ};env['LEAN_PATH']=str(a.imports.resolve())
base=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run']
cases=json.loads((here/'tuples.json').read_text())
if a.only:cases=[r for r in cases if r['case']==a.only];assert cases,'unknown --only case'
def source(c):
 n=c['case']
 if n.startswith('old-'):return a.compact_cases/(n[4:]+'.source')
 label={'nospace-interior':'interior-plt-root','nospace-absent':'no-spare-absent','nospace-empty':'no-spare-empty','optional-absent':'apt-absent','optional-empty':'apt-empty','optional-missing-kind':'apt-partial'}
 key=n.rsplit('-',1)[0];return a.role_cases/label[key]/'source'
def call(entry,args):return subprocess.run(base+[str((a.sources/(entry+'.lean')).resolve()),*map(str,args)],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=90)
def execute(c):
 d=out/c['case'];d.mkdir();src=source(c).resolve();assert sha(src)==c['source_sha256'];m=d/'middle';o=d/'removed';sentinel=b'KEEP-INDEPENDENT-SENTINEL';m.write_bytes(sentinel);o.write_bytes(sentinel);args=(['--runtime-relocations']if c['policy']=='jmprel'else[])+[src,c['request'],m,o];start=time.monotonic();q=call('PackagingAppendMain',args);r={'case':c['case'],'source':str(src),'source_sha256':sha(src),'request':c['request'],'policy':c['policy'],'exit':q.returncode,'stdout':q.stdout,'stderr':q.stderr,'seconds':time.monotonic()-start,'outputs':{n:sha(f)for n,f in [('middle',m),('removed',o)]}}
 (d/'stdout').write_text(q.stdout);(d/'stderr').write_text(q.stderr);assert sha(src)==c['source_sha256'];assert(q.returncode==0)==(c['exit']==0),(c['case'],r)
 if q.returncode==0:
  assert r['outputs']==c['outputs'],(c['case'],'emitted hashes',r)
  obs=call('OptionalRoleReadMain',[src,m,o]);(d/'observer.stdout').write_text(obs.stdout);(d/'observer.stderr').write_text(obs.stderr);assert obs.returncode==0
  rows=list(map(json.loads,obs.stdout.splitlines()));assert len(rows)==3 and all('error'not in x for x in rows);assert rows[0]['contents']==rows[1]['contents']==rows[2]['contents'];r['contents_triple_equal']=True
 else:assert m.read_bytes()==o.read_bytes()==sentinel;r['sentinels_unchanged']=True
 (d/'result.json').write_text(json.dumps(r,indent=2)+'\n');return r
results=[]
with concurrent.futures.ThreadPoolExecutor(2)as pool:
 for r in pool.map(execute,cases):
  results.append(r);(out/'report.json').write_text(json.dumps(results,indent=2)+'\n');print(r['case'],r['exit'],flush=True)
