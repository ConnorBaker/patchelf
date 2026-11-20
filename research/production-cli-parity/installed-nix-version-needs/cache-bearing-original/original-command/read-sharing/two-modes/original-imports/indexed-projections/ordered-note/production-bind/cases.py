"""Byte-compare all four public cases on both caller graphs after replay.py."""
import argparse,concurrent.futures,hashlib,json,os,subprocess
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for n in ('sdk','build','donor','inputs','expected','out'):ap.add_argument('--'+n,type=Path,required=True)
ap.add_argument('--jobs',type=int,default=2);a=ap.parse_args()
a.out.mkdir();cases=json.loads(a.expected.read_text());here=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def run(q):
 c,gen=q;label=c['case'];src=a.inputs/(label+'-cached');text=a.inputs/label/'request';out=a.out/(gen+'-'+label+'-'+c['mode'])
 assert sha(src)==c['source'] and sha(text)==c['request']
 paths=[*([a.build/'new'] if gen=='new' else []),a.build/'old',a.donor/'lib']
 r=subprocess.run([a.sdk/'bin/lean','--run',here/'CompareWitness.lean',c['mode'],src,text,'dst',out],env=dict(os.environ,LEAN_PATH=':'.join(str(x.resolve()) for x in paths)),capture_output=True,text=True)
 assert r.returncode==0,(gen,label,c['mode'],r.stdout,r.stderr)
 assert sha(out)==c['output'] and sha(src)==c['source'] and out.stat().st_size==c['size']
 return dict(case=label,mode=c['mode'],implementation=gen,source=sha(src),request=sha(text),output=sha(out),bytes=out.stat().st_size)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
 rows=list(ex.map(run,[(c,g) for c in cases for g in ['new','old']]))
for c in cases:
 file=lambda g:a.out/(g+'-'+c['case']+'-'+c['mode'])
 assert file('old').read_bytes()==file('new').read_bytes()
(a.out/'verified.json').write_text(json.dumps(rows,indent=2)+'\n')
