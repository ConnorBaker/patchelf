"""Bind a source or proof root by the compiler's actual imports, against the 92d normal ledger."""
from pathlib import Path
import gzip,hashlib,json,os,subprocess
HERE=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def collect(roots,tiers,sdk,ledger):
    tiers=[x.resolve() for x in tiers]
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':':'.join(map(str,tiers))}
    normal=json.loads(gzip.decompress(ledger.read_bytes()))['modules']
    records={}
    def visit(n):
        if n in records:return
        f=Path(*n.split('.')).with_suffix('.lean')
        home=next(x for x in tiers if (x/f.with_suffix('.olean')).is_file())
        p=home/f
        facets={ext:sha(p.with_suffix(ext)) for ext in ['.olean','.olean.server','.olean.private','.ir'] if p.with_suffix(ext).is_file()}
        source=sha(p)
        if n in normal:
            g=normal[n]
            assert (source,facets)==(g['sourceSHA'],g['facets']),n
            direct=g['direct']
        else:
            out=subprocess.check_output([sdk/'lean','--deps',f],cwd=home,env=env,text=True)
            direct=[]
            for line in out.splitlines():
                path=Path(line)
                for tier in tiers:
                    if path.is_relative_to(tier):
                        direct.append('.'.join(path.relative_to(tier).with_suffix('').parts));break
            direct=sorted(set(direct))
        records[n]=dict(source=source,facets=facets,direct=direct,physical=len(p.read_bytes().splitlines()))
        for k in direct:visit(k)
    counts={}
    for root in roots:
        visit(root)
        reached=set()
        def walk(n):
            if n in reached:return
            reached.add(n)
            for k in records[n]['direct']:walk(k)
        walk(root)
        counts[root]=[len(reached),sum(records[n]['physical'] for n in reached),sum(len(records[n]['direct']) for n in reached)]
    return {'roots':counts,'modules':records,'sdk':sha(sdk/'lean'),'normal':sha(ledger)}
