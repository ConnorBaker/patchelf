#!/usr/bin/env python3
import argparse,hashlib,json,os,pathlib,shutil,subprocess
p=argparse.ArgumentParser();p.add_argument('--lean',required=True,type=pathlib.Path);p.add_argument('--product-source',required=True,type=pathlib.Path);p.add_argument('--lean-path',required=True);p.add_argument('--output',required=True,type=pathlib.Path);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;pins=json.loads((here/'production-pins.json').read_text())
for f,h in pins['files'].items():assert hashlib.sha256((a.product_source/f).read_bytes()).hexdigest()==h,f
out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
for f in ['Types.lean','Kernel.lean']:shutil.copy2(here/f,out/f)
env=dict(os.environ);env['LEAN_PATH']=str(out)+os.pathsep+a.lean_path
reports=[]
for i,args in enumerate([['Types.lean','-o','Types.olean'],['Kernel.lean'],['--run','Types.lean']]):
 r=subprocess.run([str(a.lean.resolve()),*args],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (out/f'{i}.log').write_bytes(r.stdout);reports.append({'args':args,'status':r.returncode,'stdout_sha256':hashlib.sha256(r.stdout).hexdigest()})
 if r.returncode:raise SystemExit(r.stdout.decode(errors='replace'))
(out/'receipt.json').write_text(json.dumps({'production':pins['commit'],'results':reports,'scope':'additive kernel lemma and actual helper execution only'},indent=2)+'\n');print('PASS')
