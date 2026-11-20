"""Reopen existing23 fixtures through the normal four-argument command; no ELF execution."""
import argparse,concurrent.futures,gzip,hashlib,json,os,pathlib,subprocess
P=pathlib.Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('lake','mathlib','imports','sources','cases','out'):p.add_argument('--'+k,type=P,required=True)
p.add_argument('--only',help='one existing case for a bounded smoke')
a=p.parse_args();here=P(__file__).resolve().parent;out=a.out.resolve();out.mkdir(parents=True,exist_ok=False);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads(gzip.decompress((here.parent.parent/'packaging-optional-role/sources.json.gz').read_bytes()));f=json.loads(gzip.decompress((here.parent/'bindings.json.gz').read_bytes()))
for n,e in f.items():m[n].update(e)
for n,e in m.items():assert sha(a.sources/(n+'.lean'))==e['source']and sha(a.imports/(n+'.olean'))==e['artifact'],n
expected=json.loads((here.parent/'controls.json').read_text())
if a.only:expected={n:e for n,e in expected.items()if n==a.only};assert expected,'unknown --only'
env={k:os.environ[k]for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR')if k in os.environ};env['LEAN_PATH']=str(a.imports.resolve());base=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run']
def call(entry,args):return subprocess.run(base+[str((a.sources/(entry+'.lean')).resolve()),*map(str,args)],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=90)
def run(kv):
 n,e=kv;d=out/n;d.mkdir();src=(a.cases/n/'source').resolve();assert sha(src)==e['source'];mid=d/'middle';end=d/'removed';sentinel=b'INDEPENDENT-DEFAULT-KEEP';mid.write_bytes(sentinel);end.write_bytes(sentinel);q=call('PackagingAppendMain',[src,e['text'],mid,end]);r={'case':n,'source':str(src),'source_sha256':sha(src),'request':e['text'],'normal_four_arguments':True,'exit':q.returncode,'stdout':q.stdout,'stderr':q.stderr};assert sha(src)==e['source']and(q.returncode==0)==e['accepted'],r
 if q.returncode==0:
  r['outputs']={k:sha(p)for k,p in [('middle',mid),('removed',end)]};assert r['outputs']==e['outputs'],r
  obs=call('OptionalRoleReadMain',[src,mid,end]);(d/'observer.stdout').write_text(obs.stdout);(d/'observer.stderr').write_text(obs.stderr);assert obs.returncode==0;rows=list(map(json.loads,obs.stdout.splitlines()));assert len(rows)==3 and all('error'not in x for x in rows)and rows[0]['contents']==rows[1]['contents']==rows[2]['contents'];r['all_three_contents_equal']=True
 else:r['sentinels_unchanged']=mid.read_bytes()==end.read_bytes()==sentinel;assert r['sentinels_unchanged']
 (d/'report.json').write_text(json.dumps(r,indent=2)+'\n');return r
results=[]
with concurrent.futures.ThreadPoolExecutor(2)as pool:
 for r in pool.map(run,expected.items()):
  results.append(r);(out/'report.json').write_text(json.dumps(results,indent=2)+'\n');print(r['case'],r['exit'],flush=True)
