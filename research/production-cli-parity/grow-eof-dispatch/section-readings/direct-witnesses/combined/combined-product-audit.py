import pathlib,json,gzip,hashlib,subprocess as sp,concurrent.futures as cf,os
R=pathlib.Path(__file__).parent;W=R/'combined';a=json.load(gzip.open(R/'combined-parent.json.gz'));prefixed={k for k in a if k.startswith(('Patchelf.','Cli.'))};selected=set(json.load(open(R/'combined-product-reverse.json')));S=pathlib.Path(os.environ['PROOF_SDK']);env=dict(os.environ,LEAN_PATH=str(W),PATH=str(S)+':'+os.environ['PATH']);repo=pathlib.Path(os.environ['PROOF_REPO']);pin=(R/'combined-commit').read_text().strip();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=set(sp.check_output(['git','-C',repo,'ls-tree','-r','--name-only',pin,'lean'],text=True).splitlines());owned={k for k in prefixed if k.startswith('Cli.') or 'lean/'+k.replace('.','/')+'.lean' in paths};helpers=prefixed-owned
assert all((R/'combined-logs'/(k+'.done')).exists() for k in selected)
def read(k):
 f=W/pathlib.Path(k.replace('.','/')+'.lean');h=sha(f)
 if k in owned and k.startswith('Patchelf.'):
  assert h==hashlib.sha256(sp.check_output(['git','-C',repo,'show',pin+':lean/'+str(f.relative_to(W))])).hexdigest(),k
 else:assert h==a[k]['source'],k
 deps={}
 for x in sp.check_output([S/'lean','--deps',f.relative_to(W)],cwd=W,env=env,text=True).splitlines():
  p=pathlib.Path(x)
  if p.is_relative_to(W):deps[str(p.relative_to(W).with_suffix('')).replace('/','.')]=sha(p)
 assert set(deps)==set(a[k]['deps']),k
 if k not in selected:assert deps==a[k]['deps'] and sha(f.with_suffix('.olean'))==a[k]['artifact'],k
 if k in selected:assert json.loads((R/'combined-logs'/(k+'.done')).read_text())==[h,deps],k
 lines=f.read_text().splitlines()
 return k,{'source':h,'artifact':sha(f.with_suffix('.olean')),'direct':deps,'physical':len(lines),'nonblank':sum(bool(x.strip()) for x in lines),'facets':{ex:sha(f.with_suffix(ex)) for ex in ['.ir','.olean.private','.olean.server'] if f.with_suffix(ex).exists()}}
with cf.ThreadPoolExecutor(max_workers=4) as pool:rows=dict(pool.map(read,prefixed))
assert all(rows[n]['artifact']==h for r in rows.values() for n,h in r['direct'].items())
assert all(set(rows[k]['direct'])<=owned for k in owned)
for name,j in [('combined-lower',rows),('combined-product',{k:rows[k] for k in owned})]:(R/(name+'.json.gz')).write_bytes(gzip.compress(json.dumps(j,sort_keys=True).encode(),mtime=0))
(R/'combined-classification.json').write_text(json.dumps({'product_and_Cli':sorted(owned),'research_with_product_namespace':sorted(helpers)},indent=2)+'\n')
print('PASS',len(owned),'real shipped/Cli+',len(helpers),'unshipped namespaced research helpers, complete actualsource/facet/import bindings;',len(selected),'product rebuilt.')
