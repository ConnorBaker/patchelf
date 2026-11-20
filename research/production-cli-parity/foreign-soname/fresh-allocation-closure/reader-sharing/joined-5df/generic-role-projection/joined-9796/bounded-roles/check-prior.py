import argparse,json,hashlib,subprocess,os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
p=argparse.ArgumentParser()
for x in ['candidate','prior','sdk','out']:p.add_argument('--'+x,type=Path,required=True)
a=p.parse_args();a.out.mkdir();r=json.loads((a.prior/'receipt.json').read_text());report={}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def one(pair):
 n,c=pair;d=a.out/n;d.mkdir();src=a.prior/'cases'/n/'source';assert sha(src)==c['source'];res={}
 for dr,label in [('OriginalWitness','sourceWitness'),('RoleWitness','recordWitness'),('PurePathSequence','pure')]:
  if label=='pure' and 'pure' not in c: continue
  opts=[str(src),c['request']] if label!='pure' else [str(src),d/'middle',d/'removed',d/'repeated']
  script=a.candidate/'src'/(dr+'.lean')
  if not script.exists():script=a.prior/'src'/(dr+'.lean')
  q=subprocess.run([a.sdk/'bin/lean','--run',script,*opts],env=os.environ|{'LEAN_PATH':str(a.candidate/'olean')},cwd=script.parent,capture_output=True,text=True)
  res[label]={'status':q.returncode,'stdout':q.stdout.strip(),'stderr':q.stderr.strip()}
  assert res[label]==c[label],(n,label,res[label],c[label])
  if label=='pure' and q.returncode==0:
   for x in ['middle','removed','repeated']:
    res[x]=sha(d/x);assert res[x]==c['pure'+x.capitalize()]
 assert sha(src)==c['source'];return (n,res)
with ThreadPoolExecutor(max_workers=2) as ex:
 for n,res in ex.map(one,r['cases'].items()):report[n]=res
(a.out/'report.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
print(len(report),'matched')
