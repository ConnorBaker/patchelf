import os,sys,gzip,json,subprocess,concurrent.futures,hashlib
from pathlib import Path
s=Path(sys.argv[1]);r=Path.cwd();p=Path(__file__).resolve().parents[1];m=json.load(gzip.open(p/'inputs.json.gz'))['modules'];d=json.loads((p.parent/'combined-publication/bindings.json').read_text())['changed']
for n,v in d.items():m[n].update(source=v['source'],direct=v['imports'],facets=v['facets'])
def h(b):return hashlib.sha256(b).hexdigest()
for n,v in m.items():
    for ext,z in v['facets'].items():assert h((Path(sys.argv[2])/(n.replace('.','/')+ext)).read_bytes())==z
sroot=s/'src';lib=s/'lib';lib.mkdir(exist_ok=True)
for name in m:
    rel=Path(name.replace('.','/')+'.lean');f=sroot/rel
    if not f.exists():
        tree=s/'src'
        repo=r/'lean/.lake/packages/Cli' if str(rel).startswith('Cli/') else r
        x=subprocess.check_output(['git','-C',repo,'show',('7802da01:'+str(rel) if repo!=r else 'a98d3657d:lean/'+str(rel))]);assert h(x)==m[name]['source']
        f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(x)
    target=lib/rel.parent;target.mkdir(parents=True,exist_ok=True)
    for ext in m[name]['facets']:
        dest=(lib/rel).with_suffix(ext)
        if not dest.exists():
            source=(Path(sys.argv[2])/rel).with_suffix(ext)
            try:os.link(source,dest)
            except OSError:dest.write_bytes(source.read_bytes())
subprocess.run(['git','apply','--directory=src','-p2',str(p/'shared-role/product.patch')],cwd=s,check=True)
re={n for n in m if h((sroot/(n.replace('.','/')+'.lean')).read_bytes())!=m[n]['source']};changed=re.copy()
while True:
    more={n for n in m if re&set(m[n]['direct'])}
    if not more-re:break
    re|=more
for n in re:
    for ext in m[n]['facets']:
        (lib/(n.replace('.','/')+ext)).unlink(missing_ok=True)
sdk=Path(sys.argv[3])
env=os.environ|{'LEAN_PATH':str(lib),'PATH':str(sdk)+':'+os.environ['PATH']}
def invoke(argv):
    v=subprocess.run(argv,text=True,cwd=sroot,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if v.returncode:raise Exception(' '.join(map(str,argv))+'\n'+v.stdout)
    return v.stdout
def build(n):
    rel=n.replace('.','/');deps=[Path(k) for k in invoke([sdk/'lean','--deps',rel+'.lean']).splitlines()]
    assert sorted('.'.join(k.relative_to(lib).with_suffix('').parts) for k in deps if k.is_relative_to(lib))==sorted(m[n]['direct'])
    out=lib/(rel+'.olean')
    invoke([sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',out,rel+'.lean'])
    return n
todo=re.copy();done=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while todo:
        ready=sorted(n for n in todo if not (set(m[n]['direct'])&todo))
        assert ready
        done+=list(pool.map(build,ready));todo-=set(ready)
results=dict(base='a98d3657dfa9805a0dbf4bd4bbad47e9d58373b3',changed=sorted(changed),rebuilt=done,physical=0,nonblank=0,edges=sum(len(v['direct']) for v in m.values()),modules=len(m),bound={})
for n in m:
    b=(sroot/(n.replace('.','/')+'.lean')).read_bytes();results['physical']+=len(b.splitlines());results['nonblank']+=sum(bool(k.strip()) for k in b.splitlines())
    if n in re:results['bound'][n]=dict(source=h(b),direct=m[n]['direct'],facets={x:h((lib/(n.replace('.','/')+x)).read_bytes()) for x in m[n]['facets']})
(s/'new.json').write_text(json.dumps(results,indent=2))
print({k:v for k,v in results.items() if k!='bound'})
