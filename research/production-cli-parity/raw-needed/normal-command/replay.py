"""Rebuild only the normal-command proof leaves on an explicit coherent core replay."""
import argparse,hashlib,json,os,pathlib,shutil,subprocess
p=argparse.ArgumentParser()
for k in ['sdk','production','core-imports','candidate','arm-prepared','s390-prepared','out']:p.add_argument('--'+k,type=pathlib.Path,required=True)
p.add_argument('--variant',choices=['5df','41e','463'],default='5df');a=p.parse_args()
for k,v in vars(a).items():
 if isinstance(v,pathlib.Path):setattr(a,k,v.resolve())
here=pathlib.Path(__file__).resolve().parent;pin=json.loads((here/'pins.json').read_text())[a.variant]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.candidate)==pin['executable_sha256'],'wrong executable'
assert sha(a.arm_prepared)==pin['prepared_inputs']['arm'],'wrong ARM input'
assert sha(a.s390_prepared)==pin['prepared_inputs']['s390'],'wrong s390 input'
source_census=json.loads((here/pin['census']).read_text())
for module,n in source_census['nodes'].items():
 if n['owner']=='production':assert sha(a.production/(module+'.lean'))==n['source_sha256'],module
 elif n['owner']=='external-Cli':assert sha(a.production/'.lake/packages/Cli'/(module+'.lean'))==n['source_sha256'],module
# The core replay must have been built against these exact production sources.
a.out.mkdir();imports=a.out/'imports';shutil.copytree(a.core_imports,imports)
for f in (here/'sources').glob('*.lean'):shutil.copy2(f,imports/f.name)
if a.variant!='5df':
 for f in (here/'joint-41e').glob('*.lean'):shutil.copy2(f,imports/f.name)
lean=a.sdk/'bin/lean';assert sha(lean)==pin['sdk_sha256'],'wrong SDK'
for module,digest in pin['sources'].items():assert sha(imports/(module+'.lean'))==digest,module
cli=a.production/'.lake/packages/Cli/.lake/build/lib/lean'
env=dict(os.environ,LEAN_PATH=str(imports)+':'+str(cli))
modules=['CacheFrame','NormalFlags','CommandSource','RunCommand','PublicNeeded','NeededDispatch','MainNeeded']
for module in modules:
 with (a.out/(module+'.log')).open('wb') as log:
  subprocess.run([lean,'-o',imports/(module+'.olean'),imports/(module+'.lean')],cwd=imports,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
 log=(a.out/(module+'.log')).read_text()
 assert 'sorryAx' not in log and 'error:' not in log and 'warning:' not in log,module
r=subprocess.run([lean,'--run',imports/'QualifyNormal.lean',a.arm_prepared,a.s390_prepared],cwd=imports,env=env,capture_output=True,check=True)
(a.out/'qualify.log').write_bytes(r.stdout+r.stderr)
assert sum(x.startswith(('ADD SOURCE','REMOVE SOURCE','NOOP SOURCE')) for x in r.stdout.decode().splitlines())==16
subprocess.run(['python3',here/'native.py','--exe',a.candidate,'--lean',lean,'--imports',imports,'--cli-imports',cli,'--arm',a.arm_prepared,'--s390',a.s390_prepared,'--out',a.out/'native'],check=True)
(a.out/'report.json').write_text(json.dumps(dict(variant=a.variant,modules=modules,qualifiers=16,native_commands=24,executable_sha256=sha(a.candidate)),indent=2)+'\n')
