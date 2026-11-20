#!/usr/bin/env python3
import argparse,pathlib,subprocess,os,json,hashlib
p=argparse.ArgumentParser();p.add_argument('--sdk',required=True);p.add_argument('--parent',required=True);p.add_argument('--work',required=True);p.add_argument('--input',action='append',required=True);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;src=here/'source';work=pathlib.Path(a.work).resolve();work.mkdir(parents=True,exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(work)+':'+a.parent;lean=str(pathlib.Path(a.sdk)/'bin/lean')
for m in ['MaskedContent','PlacedDynamic','PlacedIndex','DynamicCases']:
 with (work/(m+'.log')).open('w')as out:subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(work/(m+'.olean')),m+'.lean'],cwd=src,env=env,stdout=out,stderr=subprocess.STDOUT,check=True)
r=subprocess.run([lean,'-j1','--run','DynamicCases.lean',*[str(pathlib.Path(x).resolve()) for x in a.input]],cwd=src,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
(work/'cases.stdout').write_text(r.stdout);assert r.stdout.count('Except.ok "(29, true, 197232, 632)"')==len(a.input),r.stdout
r=subprocess.run([str(pathlib.Path(a.sdk)/'bin/leanchecker'),'PlacedIndex'],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(work/'kernel.log').write_bytes(r.stdout);assert r.returncode==0
(work/'result.json').write_text(json.dumps({'scope':'four source-only research compiles; no native/product build','kernel_exit':r.returncode,'source_cases':len(a.input),'inputs':[{'sha256':hashlib.sha256(pathlib.Path(x).read_bytes()).hexdigest()}for x in a.input],'actual_rows':29,'actual_custom_default_equal':True,'helper_only_probe':{'custom':197232,'default':632,'scope':'synthetic RELA row at actual moved ABI-note address; not loader control'}},indent=2)+'\n')
print(work/'result.json')
