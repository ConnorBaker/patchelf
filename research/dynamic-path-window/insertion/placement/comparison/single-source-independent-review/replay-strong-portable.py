"""Replay elected-name alias using supplied pinned sources, builds and fixtures."""
from pathlib import Path
import argparse,subprocess,hashlib,json,tempfile,os
p=argparse.ArgumentParser()
for n in ['lake','mathlib','imports','sources','reader','ordinary','alias','out']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True);w=Path(tempfile.mkdtemp(prefix='strong-replay-',dir=a.out.resolve()));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.ordinary)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
assert sha(a.alias)=='2d272ea758cb49806d417877ffb51a87b3d877158f5a22c848f44ae8849f13a7'
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','TMPDIR','LANG','LC_ALL','ELAN_HOME']};env['LEAN_PATH']=str(a.imports.resolve());rows=[]
for label,src,mod,ok in [('ordinary-strong',a.ordinary,'SingleSourceRetainedMain',True),('ordinary-low',a.ordinary,'SingleSourceRawMain',True),('alias-low',a.alias,'SingleSourceRawMain',True),('alias-strong',a.alias,'SingleSourceRetainedMain',False)]:
 target=w/(label+'.elf');assert target.resolve()!=src.resolve();before=sha(src);source=a.sources/(mod+'.lean');cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(source.resolve()),str(src.resolve()),str(target),'$ORIGIN/lib'];r=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=120);assert sha(src)==before
 row={'label':label,'command':cmd,'source_sha256':before,'module_sha256':sha(source),'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'target_sha256':sha(target) if target.exists() else None};rows.append(row)
 assert (r.returncode==0)==ok and target.exists()==ok,row
 if not ok:assert r.stderr=='uncaught exception: retained elected name aliases new write\n',row
 if label.startswith('ordinary'):assert sha(target)=='a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886'
for label,src,expected in [('ordinary',a.ordinary,0),('alias',a.alias,1)]:
 target=w/(label+'-low.elf');cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(a.reader.resolve()),str(src.resolve()),str(target)];r=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=120);row={'label':label+'-readers','command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr};rows.append(row);assert r.returncode==expected,row
 assert 'changedSelectedSymbolNames='+str(expected) in r.stdout,row
(w/'report.json').write_text(json.dumps({'status':'pass','cases':rows},indent=2)+'\n');print(w/'report.json')
