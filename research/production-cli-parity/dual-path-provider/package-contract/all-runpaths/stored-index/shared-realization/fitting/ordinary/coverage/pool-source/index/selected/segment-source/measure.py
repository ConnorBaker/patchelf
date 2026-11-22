import subprocess as sp,os,sys,json,hashlib,gzip
from pathlib import Path
def measure(sdk,u,l,native,roots,middle=None):
    sdk,u,l=map(Path,(sdk,u,l))
    tiers=[u,Path(middle),l] if middle else [u,l]
    env=os.environ|{'LEAN_PATH':':'.join(map(str,tiers)),'PATH':str(sdk)+':'+os.environ['PATH']}
    def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
    graph={}
    def visit(n):
        if n in graph:return
        name=Path(*n.split('.')).with_suffix('.lean')
        f=next(t/name for t in tiers if (t/name).exists())
        direct=[]
        for art in map(Path,sp.check_output([sdk/'lean','--deps',f],env=env,cwd=f.parent,text=True).splitlines()):
            tier=next((p for p in tiers if art.is_relative_to(p)),None)
            if tier is None:
                assert art.is_relative_to(sdk.parent/'lib/lean'),art
                continue
            mod='.'.join(art.relative_to(tier).with_suffix('').parts)
            visit(mod);direct.append(mod)
            assert sha(art)==graph[mod]['facets']['.olean'],(n,mod,art)
        row={'sourceSHA':sha(f),'physical':len(f.read_bytes().splitlines()),'direct':direct,'facets':{e:sha(f.with_suffix(e)) for e in ('.olean','.olean.private','.olean.server','.ir') if f.with_suffix(e).exists()}}
        if n in native:
            orig=native[n]
            assert all(row[k]==orig[k] for k in ['sourceSHA','physical','facets']),(n,'native')
            assert sorted(set(row['direct']))==sorted(set(orig['direct'])),(n,'native imports',row['direct'],orig['direct'])
        graph[n]=row
    for root in roots: visit(root)
    def cost(roots):
        seen=set()
        def crawl(n):
            if n not in seen:
                seen.add(n)
                for m in graph[n]['direct']:crawl(m)
        for n in roots:crawl(n)
        return {'modules':len(seen),'physical':sum(graph[n]['physical'] for n in seen),'direct':sum(len(graph[n]['direct']) for n in seen)}
    return graph,{**{n:cost([n]) for n in roots},'all':cost(roots)}
