from pathlib import Path
import json,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
import argparse
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
parser=argparse.ArgumentParser(description="Materialize original-source assignments and reopen each qualified result.")
for name in ("lean","previous","sources","scanner","printer","out"):
    parser.add_argument(name,type=Path)
args=parser.parse_args()

from check import check,sha,store
old=json.loads((args.previous/'result.json').read_text())
sources,scanner,printer=args.sources,args.scanner,args.printer
out=args.out.resolve();out.mkdir()
allrows=old['controls']+[dict(kind=k,case='absent-text',request='$ORIGIN/unavailable-new-name',watches=[(v,32)]) for k,v in [('pool',466),('independent',564)]]
def one(r):
    k,t,qs=r['kind'],r['case'],r['watches']
    src=(sources/(k+'.so')).resolve(); dst=out/(k+'-'+t+'.so'); dst.write_bytes(b'preexisting destination\n'); orig=sha(src)
    a=subprocess.run([args.lean.resolve(),'--run',here/'JointEmit.lean',src,dst,r['request'],*[f'{v},{l}' for v,l in qs]],text=True,capture_output=True)
    item=dict(kind=k,case=t,request=r['request'],watches=qs,src=orig,rc=a.returncode,stdout=a.stdout.strip(),stderr=a.stderr.strip())
    assert sha(src)==orig
    if a.returncode==0:
        x=check(dst,scanner,printer,qs); before=check(src,scanner,printer,qs)
        assert x['native']['now']['extra']==before['native']['now']['extra']
        assert x['native']['now']['paths']==[[29,r['request']]]
        item.update(output=x,old_output=r['edited']['sha256'],same_as_old=x['sha256']==r['edited']['sha256'])
    else:
        assert dst.read_bytes()==b'preexisting destination\n'
        item['destination_unchanged']=True
    (out/(k+'-'+t+'.json')).write_text(json.dumps(item,indent=2)+'\n')
    return item
with ThreadPoolExecutor(max_workers=3) as ex: got=list(ex.map(one,allrows))
(out/'result.json').write_text(json.dumps(got,indent=2)+'\n')
