from pathlib import Path
import concurrent.futures as cf,hashlib,json,os,subprocess as sp,time
import argparse
p=argparse.ArgumentParser()
for key in ['build','donor','sdk','fixtures','out','repo']:p.add_argument('--'+key,required=True,type=Path)
p.add_argument('--extra-old',type=Path)
a=p.parse_args();z=Path(__file__).resolve().parent
d=a.out.resolve();d.mkdir(parents=True,exist_ok=True)
old=[a.extra_old.resolve()] if a.extra_old else []
env={**os.environ,'PATH':str(a.sdk.resolve()/'bin')+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,[a.build.resolve()/'joint',a.build.resolve()/'old']+old+[a.donor.resolve()/'lib']))}
base="research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/ordered-note/production-bind/"
result=json.loads(sp.check_output(['git','-C',a.repo.resolve(),'show','9594217f70750e263511e569b3220e75307328ac:'+base+'public-results.json']))
cases=[x for x in result if x['comparison']=='new']
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(c):
 file=a.fixtures.resolve()/(c['case']+'-cached');q=a.fixtures.resolve()/c['case']/'request';out=d/(c['case']+'-'+c['mode']+'.elf')
 assert h(file)==c['source'] and h(q)==c['request'];tm=time.monotonic()
 r=sp.run(['lean','--run',z/'proof/CompareWitness.lean',c['mode'],file,q,'dst',out],env=env,cwd=d,capture_output=True,text=True)
 assert r.returncode==0,(r.stdout,r.stderr)
 assert h(out)==c['output'] and h(file)==c['source']
 print(c['case'],c['mode'],h(out),time.monotonic()-tm,flush=True)
 return dict(input=c['source'],request=c['request'],case=c['case'],mode=c['mode'],output=h(out),bytes=out.stat().st_size,elapsed=time.monotonic()-tm)
with cf.ThreadPoolExecutor(4) as ex:items=list(ex.map(run,cases))
(d/'results.json').write_text(json.dumps(items,indent=2)+'\n')

absent=sp.check_output(['lean','--run',z/'proof/CommandCases.lean',a.fixtures.resolve()/'unversioned-x93gdb8u/cached-consumer.so','.'],env=env,cwd=d,text=True)
assert absent==(z/'results/absent-joined.log').read_text()
print(absent,end='')
