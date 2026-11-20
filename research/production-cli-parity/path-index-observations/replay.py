"""Bounded interpreter replay; requires established fd parent facets, no native build."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess
p=argparse.ArgumentParser()
for n in ['lean','cli-imports','old-imports','ffi','base-fixture','out']:p.add_argument('--'+n,required=True)
p.add_argument('--new-imports');p.add_argument('--repo');a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;out=pathlib.Path(a.out).resolve();out.mkdir(parents=True,exist_ok=False)
manifest=json.loads(gzip.decompress((here/'source-artifacts.json.gz').read_bytes()));sha=lambda b:hashlib.sha256(b).hexdigest()
old=pathlib.Path(a.old_imports).resolve();new=pathlib.Path(a.new_imports).resolve() if a.new_imports else out/'olean';new.mkdir(parents=True,exist_ok=True)
for n,m in manifest['modules'].items():
 q=pathlib.Path(n.replace('.','/')).with_suffix('.olean');assert sha((old/q).read_bytes())==m['parent_olean_sha256'],n
baseenv={k:os.environ[k] for k in ['PATH','LC_ALL'] if k in os.environ};records=[]
def run(label,cmd,imports,check=True):
 env=dict(baseenv,LEAN_PATH=str(imports)+':'+str(old)+':'+a.cli_imports)
 r=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=120)
 rec=dict(label=label,argv=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr);records.append(rec);(out/'report.json').write_text(json.dumps(records,indent=2)+'\n')
 if check and r.returncode:raise RuntimeError(label+': '+r.stdout+r.stderr)
 return r
if not a.new_imports:
 if not a.repo:raise SystemExit('--repo needed to rebuild exact candidate sources')
 for n in manifest['build_order']:
  m=manifest['modules'][n];src=out/'source'/pathlib.Path(n.replace('.','/')).with_suffix('.lean');src.parent.mkdir(parents=True,exist_ok=True)
  raw=subprocess.check_output(['git','-C',a.repo,'show',manifest['candidate']+':'+m['path']]);assert sha(raw)==m['after_source_sha256'];src.write_bytes(raw)
  obj=new/pathlib.Path(n.replace('.','/')).with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
  run('strict '+n,[a.lean,'-j1','-DwarningAsError=true','-o',str(obj),str(src)],new)
else:
 for n in manifest['build_order']:
  q=pathlib.Path(n.replace('.','/')).with_suffix('.olean');assert sha((new/q).read_bytes())==manifest['modules'][n]['selected_olean_sha256'],n
subprocess.run(['python3',str(here/'make-counter.py'),a.base_fixture,str(out/'counter.so'),str(out/'operand')],check=True)
assert sha((out/'counter.so').read_bytes())=='c5cb9f9c8afdd3029d66f824c5e3e05d2406dbf5c92731eb813b0f4716cb0b50'
for source in ['SourceWitness.lean','SingleWindow.lean']:
 run('proof '+source,[a.lean,'-j1','-DwarningAsError=true','-o',str(out/(source[:-5]+'.olean')),str(here/source)],old)
run('source-only Resources',[a.lean,'--run',str(here/'SourceWitness.lean'),str(out/'counter.so'),str(out/'operand')],old)
# Original Lake package and direct interpreter compilation spell this wrapper differently.
include=pathlib.Path(a.lean).resolve().parent.parent/'include';shim=out/'ffi-alias.so'
subprocess.run(['cc','-shared','-fPIC','-I'+str(include),str(here/'ffi-alias.c'),str(pathlib.Path(a.ffi).resolve()),'-Wl,-rpath,'+str(pathlib.Path(a.ffi).resolve().parent),'-o',str(shim)],check=True)
for label,imports in [('before',old),('after',new)]:
 target=out/(label+'.so');cmd=[a.lean,'--load-dynlib='+str(pathlib.Path(a.ffi).resolve())]
 if label=='after':cmd+=['--load-dynlib='+str(shim)]
 cmd+=['--run',str(here/'Command.lean'),'--set-rpath','@'+str(out/'operand'),'--output',str(target),str(out/'counter.so')]
 r=run('actual normal '+label,cmd,imports,False)
 if label=='before':assert r.returncode!=0 and not target.exists() and 'fresh counted pool requires common source bytes and PHT' in r.stdout+r.stderr
 else:assert r.returncode==0 and sha(target.read_bytes())=='005c0c9d0bf66868181702fd43e3985fc34619fa70654f16a023c6136cec72c8'
x=(out/'counter.so').read_bytes();y=(out/'after.so').read_bytes();assert [(i,a,b) for i,(a,b) in enumerate(zip(x,y)) if a!=b]==[(65432,70,38)]
run('reopened ordinary observations',[a.lean,'-j1','-DwarningAsError=true','--run',str(here/'Observe.lean'),str(out/'counter.so'),str(out/'after.so'),str(out/'operand'),'run'],new)
print('PASS: source Resources, exact window theorem, actual normal refusal→success, sole scalar-byte change')
