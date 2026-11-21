import concurrent.futures,gzip,hashlib,json,os,subprocess as sp
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def audit(roots,modules,lean):
    def one(n):
        k=Path(*n.split('.')); f=next(x for w in roots if (x:=(w/k).with_suffix('.olean')).is_file()); src=f.with_suffix('.lean')
        assert src.is_file(),n
        deps=sp.check_output([lean,'--deps',src],env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,roots))},text=True).splitlines()
        imports=[]
        for dep in map(Path,deps):
            for w in roots:
                if dep.is_relative_to(w):
                    imports.append('.'.join(dep.relative_to(w).with_suffix('').parts));break
        raw=src.read_bytes().splitlines()
        return n,dict(source=sha(src),artifact=sha(f),facets={e:sha(x) for e in ['.ir','.olean.private','.olean.server'] if (x:=f.with_suffix(e)).is_file()},imports=imports,physical=len(raw),nonblank=sum(bool(t.strip()) for t in raw))
    with concurrent.futures.ThreadPoolExecutor(5) as pool: return dict(pool.map(one,modules))
def closure(all,top):
    reached=set()
    def visit(n):
        if n in reached:return
        reached.add(n)
        for dep in all[n]['imports']:visit(dep)
    visit(top);return {n:all[n] for n in sorted(reached)}
def write(path,data):path.write_bytes(gzip.compress(json.dumps(data,sort_keys=True).encode(),mtime=0))
if __name__=='__main__':
    d=Path.cwd(); old=json.load(gzip.open('ledger.json.gz')); names=set(old)|{'Patchelf.Elf.PathRoleRequest','Standalone','StandaloneArgs','StandalonePublish'}
    sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean'
    new=audit([d/'candidate',d/'parent'],names,sdk)
    costs={}
    for tag,n,t in [('original-main',old,'Patchelf.Main'),('current-main',new,'Patchelf.Main'),('original-group',old,'GroupedConstruction'),('current-group',new,'GroupedConstruction'),('current-standalone',new,'Standalone')]:
        graph=closure(n,t); costs[tag]=dict(modules=len(graph),physical=sum(x['physical'] for x in graph.values()),nonblank=sum(x['nonblank'] for x in graph.values()),edges=sum(len(x['imports']) for x in graph.values()))
        if t=='Standalone':write(d/'bindings.json.gz',graph)
    print(json.dumps(costs,indent=2));(d/'cost.json').write_text(json.dumps(costs,indent=2)+'\n')
