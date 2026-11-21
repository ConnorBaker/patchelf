"""GIT SDK_BIN matched_ecbf matched_0ba004. Only proof roots are compiled."""
import json,tempfile,sys,subprocess,os,shutil,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
repo,sdk,old,new=map(lambda p:Path(p).resolve(),sys.argv[1:])
H=json.loads((D/'roots.json').read_text())
def source(rev,tail):
 files=subprocess.check_output(['git','-C',repo,'diff-tree','--no-commit-id','--name-only','-r',rev],text=True).splitlines()
 path,=[p for p in files if p.endswith(tail)]
 return subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
with tempfile.TemporaryDirectory() as tmp:
 for tag,base,modules in [('old',old,['Success','WPFallback','WPSuccess']),('src',new,['Guard','Shared','WPFallback','WPGuard','WPShared'])]:
  r=Path(tmp)/tag;r.mkdir()
  env={**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(r)+':'+str(base)}
  for mod in modules:
   f=r/(mod+'.lean')
   if mod=='Success':f.write_bytes(source('b8ec3bf0e','/Success.lean'))
   elif mod=='Guard':f.write_bytes(source('2ccaab9d3','/Guard.lean'))
   elif mod in ['WPSuccess','WPGuard']:
    shutil.copyfile(r/(mod[2:]+'.lean'),f)
    subprocess.run(['patch',f,D/(mod+'.patch')],check=True,cwd=r,stdout=subprocess.DEVNULL)
   elif mod=='WPShared':f.write_text((D/'Shared.lean').read_text().replace('import Guard','import WPGuard').replace('CacheTerminal','WPTerminal'))
   else:shutil.copyfile(D/f.name,f)
   subprocess.run([sdk/'lean','-DwarningAsError=true','-o',mod+'.olean',f.name],cwd=r,env=env,check=True)
   for ext,sha in H[tag+'/'+mod].items():assert hashlib.sha256((r/(mod+ext)).read_bytes()).hexdigest()==sha,(tag,mod,ext)
  for m in (['Success','WPSuccess'] if tag=='old' else ['Shared','WPShared']):subprocess.run([sdk/'leanchecker',m],env=env,cwd=r,check=True)
 print('PASS matched direct/WP proofs on both product revisions')
