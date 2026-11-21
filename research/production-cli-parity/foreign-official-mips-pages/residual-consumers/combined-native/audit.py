"""Verify the joined native records against Git sources, present facets and actual compiler imports."""
from pathlib import Path
import argparse,subprocess,os,gzip,json,hashlib
from concurrent.futures import ThreadPoolExecutor
p=argparse.ArgumentParser()
for k in ['repo','cli-repo','project','cli-source','lib','ir','receipt','lean','native','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();rec=json.load(gzip.open(a.receipt));modules=rec['modules'];sha=lambda b: hashlib.sha256(b).hexdigest()
def check(name):
 rel=Path(*name.split('.'));iscli=name.split('.')[0]=='Cli';stem=(a.cli_source if iscli else a.project)/rel
 f=stem.with_suffix('.lean');revision='7802da01beb530bf051ab657443f9cd9bc3e1a29'if iscli else rec['source']
 gitpath=str(rel.with_suffix('.lean'))if iscli else 'lean/'+str(rel.with_suffix('.lean'))
 blob=subprocess.check_output(['git','-C',a.cli_repo if iscli else a.repo,'show',revision+':'+gitpath])
 r=modules[name]
 assert sha(blob)==sha(f.read_bytes())==r['source']
 for root,suffix,field in [(a.lib,'.olean','olean'),(a.lib,'.ir','ir'),(a.ir,'.c','C'),(a.ir,'.c.o.export','object')]:
  assert sha((root/rel.with_suffix(suffix)).read_bytes())==r[field],name
 actual=subprocess.check_output([a.lean,'--deps',f],env=dict(os.environ,LEAN_PATH=str(a.lib)),text=True).splitlines()
 return name,[str(Path(s).relative_to(a.lib).with_suffix('')).replace('/','.')for s in actual if Path(s).is_relative_to(a.lib)]
with ThreadPoolExecutor(max_workers=6)as ex: deps=dict(ex.map(check,modules))
from functools import cache
@cache
def closure(n):return set(deps[n]).union(*(closure(x)for x in deps[n]))
for n,r in modules.items():assert r['importHashes']=={q:modules[q]['olean']for q in closure(n)},n
assert sha(a.native.read_bytes())==rec['native']
info=dict(source=rec['source'],native=rec['native'],modules=len(modules),sourceBound=True,directImports=sum(map(len,deps.values())),transitiveBindings=sum(len(closure(n))for n in modules),directGraph=deps)
a.out.write_text(json.dumps(info,sort_keys=True,indent=2)+'\n')
