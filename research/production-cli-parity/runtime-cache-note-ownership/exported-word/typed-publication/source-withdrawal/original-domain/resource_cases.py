"""Independently acquire resource records, then compare the literal selected outputs."""
import argparse, concurrent.futures, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('src','lib','sdk','elf','out'): p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--report',type=Path)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
old,live='wm71mgcaygrmf7nh2fhxysdr5d8nd0m3','zl52kaadq4njc0qbbnpnvb9r15hyj25l'
P,Q='/nix/store/'+live+'-x','/nix/store/'+old+'-y'
base=a.elf.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(base)=='c724a1194d8979fddfa730bccfe7bbef0ed96b5746d6d4cb3b2594f37a91c321'
def run(case):
 mode,test=case
 f=a.out/(mode+'-'+test+'.so')
 data=bytearray(base)
 if test=='extra7':data[198040]=55
 if test=='duplicate':data[198040:198072]=old.encode()
 f.write_bytes(data)
 text={'repeat':P,'recreated':P+':'+Q}.get(test,P+':'+P)
 va={'owner':'196620','descriptor':'196628','unmapped':'4294967295'}.get(test,'196616')
 cmd=[a.sdk/'bin/lean','--run',a.src/'CommonCases.lean',f,mode,text,va,old,live]
 env={**os.environ,'LEAN_PATH':str(a.lib)}
 r=subprocess.run(cmd,env=env,capture_output=True,text=True)
 yes=test in ('word','owner','extra7')
 assert (r.returncode==0)==yes,(mode,test,r.stdout,r.stderr)
 if yes:assert r.stdout.strip()=='11'
 assert f.read_bytes()==data
 return {'mode':mode,'case':test,'source':sha(data),'rc':r.returncode,'stdout':r.stdout.strip(),'diagnostic':r.stderr.strip()}
modes=('withdraw','reclassify')
cases=[(m,test) for m in modes for test in ('word','owner','descriptor','duplicate','recreated','unmapped','extra7','repeat')]
with concurrent.futures.ThreadPoolExecutor(3) as e:rows=list(e.map(run,cases))
for m,pin in zip(modes,['30fbe195','6015aa8d']):
 out=a.out/('published-'+m)
 cmd=[a.sdk/'bin/lean','--run',a.src/'RoleCommonRun.lean',a.elf,m,P+':'+P,old,live,out]
 subprocess.run(cmd,check=True,env={**os.environ,'LEAN_PATH':str(a.lib)})
 h=sha(out.read_bytes())
 assert h.startswith(pin)
 rows.append({'mode':m,'case':'registered-publication','output':h})
expected=Path(__file__).with_name('resource-cases.json')
if expected.exists():assert json.loads(expected.read_text())==rows
if a.report:a.report.write_text(json.dumps(rows,indent=2)+'\n')
print('16 independent source applications and 2 actual publications passed')
