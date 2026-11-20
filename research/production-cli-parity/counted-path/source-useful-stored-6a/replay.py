"""Rebuild each non-SDK source imported by Public in a fresh tree and run source admission."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess
P=pathlib.Path
parser=argparse.ArgumentParser()
for arg in ('sdk','production','research','new','out','source','operand'):
    parser.add_argument('--'+arg,type=P,required=True)
a=parser.parse_args()
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
lib=out/'objects'; lib.mkdir()
stage=out/'sources';stage.mkdir()
sdk=a.sdk.resolve(); lean=sdk/'bin/lean'
roots={'research':a.research.resolve(),'production':a.production.resolve(),'new':a.new.resolve()}
env=dict(os.environ,LEAN_PATH=str(lib))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def resolve(n):
    for group in ('new','production','research'):
        p=roots[group]/(n.replace('.','/')+'.lean')
        if p.exists(): return group,p
    return None,None
def dependency(n):
    p=sdk/'src/lean'/(n.replace('.','/')+'.lean')
    return [x for line in p.read_text().splitlines() if (m:=re.match(r'^(?:public |private |meta )*import (?:all )?([\w.]+)\s*(?:--.*)?$',line)) for x in [m[1]]]
nodes={}
def visit(n):
    if n in nodes: return
    typ,src=resolve(n); assert src, n
    dest=stage/(n.replace('.','/')+'.lean');dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(src.read_bytes())
    lines=dest.read_text().splitlines()
    imports=[m[1] for line in lines if (m:=re.match(r'^(?:public |private |meta )*import (?:all )?([\w.]+)\s*(?:--.*)?$',line))]
    nodes[n]=dict(group=typ,source=sha(dest),physical=len(lines),nonblank=sum(bool(x.strip()) for x in lines),imports=[x for x in imports if resolve(x)[0]],sdk=[x for x in imports if not resolve(x)[0]])
    for i in nodes[n]['imports']:visit(i)
visit('Public')
def compile(n):
    dest=lib/(n.replace('.','/')+'.olean');dest.parent.mkdir(exist_ok=True,parents=True)
    src=stage/(n.replace('.','/')+'.lean')
    deps=subprocess.run([lean,'--deps',src],env=env,cwd=stage,capture_output=True,text=True,check=True).stdout.splitlines()
    non=[str(P(x).relative_to(lib).with_suffix('')).replace('/','.') for x in deps if P(x).is_relative_to(lib)]
    assert set(non)==set(nodes[n]['imports']),(n,non,nodes[n])
    nodes[n]['sdk']=[str(P(x).relative_to(sdk/'lib/lean').with_suffix('')).replace('/','.') for x in deps if not P(x).is_relative_to(lib)]
    result=subprocess.run([lean,'-j1','-DwarningAsError=true','-o',dest,src.relative_to(stage)],env=env,cwd=stage,capture_output=True,text=True)
    (out/(n+'.log')).write_text(result.stdout+result.stderr)
    if result.returncode or 'sorryAx' in result.stdout: raise RuntimeError(n+': '+result.stdout+result.stderr)
    nodes[n]['artifact']=sha(dest)
    print(n,flush=True)
done=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
    while len(done)<len(nodes):
        ready=[n for n,d in nodes.items() if n not in done and set(d['imports'])<=done]
        assert ready
        list(ex.map(compile,ready));done.update(ready)
summary={k:{'modules':len(v),'physical':sum(x['physical'] for x in v),'nonblank':sum(x['nonblank'] for x in v)} for k in roots if (v:=[d for d in nodes.values() if d['group']==k])}
(out/'manifest.json').write_text(json.dumps({'modules':nodes,'summary':summary},indent=2)+'\n');print(summary,flush=True)
f=roots['new']/'SourceProbe.lean'
subprocess.run([lean,'--run',f,a.source.resolve(),a.operand.resolve(),out],env=env,cwd=stage,check=True)
