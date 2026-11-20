import argparse,subprocess,json,os,hashlib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
p=argparse.ArgumentParser()
for x in ['cases','sdk','imports','driver','out']:p.add_argument('--'+x,required=True,type=lambda x:Path(x).resolve())
p.add_argument('--additional-import',type=Path, action='append',default=[])
p.add_argument('--expect-theorem',default='source_publish_both')
a=p.parse_args();meta=json.loads((a.cases/'inputs.json').read_text())
def check(pair):
 k,c=pair;f=a.cases/k/'source';assert hashlib.sha256(f.read_bytes()).hexdigest()==c['sha']
 r=subprocess.run([a.sdk/'bin/lean','--run',a.driver,f,c['request']],cwd=a.driver.parent,env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str, [a.imports,*a.additional_import]))},capture_output=True,text=True)
 assert a.expect_theorem in r.stdout and ('original source proves' in r.stdout if not r.returncode else 'uncaught exception:' in r.stderr),(k,r.stdout,r.stderr)
 print(k,r.returncode,flush=True);return (k,dict(status=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip()))
with ThreadPoolExecutor(max_workers=2) as ex:results=dict(ex.map(check,meta.items()))
a.out.write_text(json.dumps(results,indent=2)+'\n')
