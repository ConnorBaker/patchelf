from pathlib import Path
import argparse,subprocess,os,json,hashlib
p=argparse.ArgumentParser()
p.add_argument('sdk',type=Path);p.add_argument('project',type=Path);p.add_argument('lib',type=Path);p.add_argument('proof',type=Path)
a=p.parse_args()
env={**os.environ,'LEAN_PATH':str(a.lib.resolve())};nodes={}
def visit(m,path):
 if m in nodes:return
 deps=subprocess.check_output([a.sdk/'bin/lean','--deps',path],env=env,text=True).splitlines()
 raw=path.read_bytes(); lines=raw.splitlines()
 d=[str(Path(x).relative_to(a.lib.resolve()).with_suffix('')) for x in deps if Path(x).is_relative_to(a.lib.resolve())]
 nodes[m]=dict(sha256=hashlib.sha256(raw).hexdigest(),physical=len(lines),nonblank=sum(bool(x.strip())for x in lines),imports=d)
 for n in d:visit(n,a.project/(n+'.lean'))
visit('Choice',a.proof)
print(json.dumps(dict(nodes=nodes,production=dict(modules=len(nodes)-1,physical=sum(x['physical'] for n,x in nodes.items() if n!='Choice'),nonblank=sum(x['nonblank'] for n,x in nodes.items() if n!='Choice'))),sort_keys=True,indent=2))
