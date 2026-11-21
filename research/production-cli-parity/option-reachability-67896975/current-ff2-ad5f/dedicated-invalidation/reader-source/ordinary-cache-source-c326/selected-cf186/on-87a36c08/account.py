"""Reconcile the selected removal theorem with its candidate and the other candidate public graph."""
import argparse,gzip,json,hashlib,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',type=Path,required=True);p.add_argument('--packet',type=Path,required=True);a=p.parse_args()
new=json.load(gzip.open(a.packet/'bindings.json.gz'));oldpin='136e67532dbf7016501184dea50d4aa0ea57733e:research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326/selected-cf186/selected.json.gz'
samepin='2b0a83e56e60b63847ae97693d290e2fae651e00:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-87a36c086/bindings.json.gz'
get=lambda tag:subprocess.check_output(['git','-C',a.repo,'show',tag])
prior=json.loads(gzip.decompress(get(oldpin)));other=json.loads(gzip.decompress(get(samepin)));prod='87a36c08603b3eb9d66351c56a867c80dec9245e'
def info(k):
    r=other[k];return dict(source=r['source'],direct=r['direct'],facets={'.olean':r['artifact'],**r['facets']},physical=r['physical'],nonblank=r['nonblank'])
same=[k for k in new.keys()&other.keys() if new[k]==info(k)]
bad=sorted((new.keys()&other.keys())-set(same));assert bad==['ModeChain','ModeVirtualFrame'],bad
assert all(set(new[k]['direct'])<=set(same)for k in same)
assert all(new[d]['facets']['.olean']==h for r in new.values()for d,h in r['direct'].items())
def visit(k,reached):
    if k in reached:return
    reached.add(k)
    for n in new[k]['direct']:visit(n,reached)
r=set();visit('OrdinaryCacheSource',r);assert set(new)==r
product=[k for k in new if k.startswith(('Cli.','Patchelf.'))]
assert set(product)<=set(same)
for k in product:
    if k.startswith('Patchelf.'):
        assert hashlib.sha256(get(prod+':lean/'+k.replace('.','/')+'.lean')).hexdigest()==new[k]['source']
native=json.loads(gzip.decompress(get('8cc6c73393dae95baf1327b71cfdca3cc53857b8:research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/located-provider/native-87a36c08/bindings.json.gz')))
interfaces=0
for k in product:
    deps=set();visit(k,deps)
    assert deps-{k}==set(native['setups'][k]['imports'])
    if k.startswith('Patchelf.'):assert new[k]['source']==native['sources']['lean/'+k.replace('.','/')+'.lean']
    interfaces+=int(new[k]['facets']['.olean']==native['roots'][k])
upper=set(new)-set(product)
assert len(upper)==40
delta=sorted(k for k in upper if new[k]['source']!=prior[k]['source'])
assert delta==['FilePrefix'],delta
out=dict(product=prod,nodes=len(new),project=len(product),research=len(upper),edges=sum(len(v['direct'])for v in new.values()),physical=sum(v['physical']for v in new.values()),nonblank=sum(v['nonblank']for v in new.values()),sourceAndFacetHashes=sum(len(v['facets'])+1 for v in new.values()),otherPublicCompleteShared=len(same),otherPublicDistinctBindings=bad,researchSourceDelta=delta,normalMatchedInterfaces=interfaces,normalSourceAndSetupMembership=len(product),native=native['native'],previousNodes=len(prior),previousPhysical=sum(v['physical']for v in prior.values()))
print(json.dumps(out,indent=2))
