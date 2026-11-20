"""Rebuild the two public removal roots from the a2ff research stage and frozen 878d product."""
from pathlib import Path
import argparse,gzip,hashlib,json,shutil,subprocess,sys
p=argparse.ArgumentParser()
for name in ('sdk','parent-stage','product','native-receipt','parent-graph','out'):
    p.add_argument('--'+name,type=lambda s:Path(s).resolve(),required=True)
p.add_argument('--verify-stage',type=lambda s:Path(s).resolve())
p.add_argument('--sources',type=lambda s:Path(s).resolve(),action='append',required=True)
a=p.parse_args();here=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
expected=json.loads(gzip.decompress((here/'whole.json.gz').read_bytes()));previous=json.loads(gzip.decompress(a.parent_graph.read_bytes()))
assert sha(a.parent_graph)==expected['baseline']
a.out.mkdir(parents=True,exist_ok=False)
for m,node in expected['nodes'].items():
    if node['owner']!='research':continue
    prior=previous['nodes'].get(m)
    if prior and prior['source']==node['source']:continue
    files=(f for d in a.sources for f in d.rglob(Path(m+'.lean').name) if sha(f)==node['source'])
    f=next(files,None)
    if not f:raise FileNotFoundError(m+'.lean with digest '+node['source'])
    dst=a.out/'src'/(m+'.lean');dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,dst)
cmd=[sys.executable,here/'rebind.py','--sdk',a.sdk,'--previous',a.parent_stage,'--baseline',a.parent_graph,'--product',a.product,'--native-receipt',a.native_receipt,'--stage',a.out]
for m in expected['roots']:cmd.extend(['--root',m])
if a.verify_stage:
    built=a.verify_stage
else:
    subprocess.run(cmd,check=True)
    built=a.out
result=json.loads(gzip.decompress((built/'rebind.json.gz').read_bytes()))
for m,record in expected['nodes'].items():
    actual=result['nodes'][m]
    assert all(actual[k]==record[k] for k in ('source','imports','facets','owner')),m
print('verified',len(expected['nodes']),'source and artifact records')

for m,node in expected['nodes'].items():
    for suffix,digest in node['facets'].items():
        member=m+suffix
        dest=a.out/'bound'/member;dest.parent.mkdir(exist_ok=True,parents=True)
        assert sha(built/'olean'/member)==digest
        shutil.copyfile(built/'olean'/member,dest)
