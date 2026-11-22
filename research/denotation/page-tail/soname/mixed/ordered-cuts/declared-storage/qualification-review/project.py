"""Rebind the projected header at the actual owner and final validation consumers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(sdk,tiers,stage,*args):
    return subprocess.check_output(args,cwd=stage,env={**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],
        'LEAN_PATH':':'.join(map(str,[stage,*tiers]))},stderr=subprocess.STDOUT,text=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path)
    parser.add_argument('tiers',type=Path,nargs='+',help='Compiled extended-public lookup paths in priority order')
    parser.add_argument('--receipt',type=Path)
    args=parser.parse_args();sdk=args.sdk.resolve();tiers=[p.resolve() for p in args.tiers]
    graph=json.loads(gzip.decompress((HERE.parent/'extended-public/bindings.json.gz').read_bytes()))
    g=graph['modules']
    def find(n,ext):
        return next((p/Path(*n.split('.'))).with_suffix(ext) for p in tiers if (p/Path(*n.split('.'))).with_suffix(ext).is_file())
    for n,r in g.items():
        for ext,h in {'.lean':r['source'],**r['facets']}.items():assert sha(find(n,ext))==h,(n,ext)
    changed={'StorageOwner','CutWire'}
    while extra:={n for n,r in g.items() if n not in changed and changed.intersection(r['direct'])}:
        changed.update(extra)
    with tempfile.TemporaryDirectory(prefix='patchelf-header-proof-') as tmp:
        dest=Path(tmp);done=set()
        (dest/'WireHeader.lean').write_bytes((HERE/'WireHeader.lean').read_bytes())
        def build(n):
            run(sdk,tiers,dest,sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',n+'.lean')
            done.add(n)
        build('WireHeader')
        while changed-done:
            n=next(n for n in sorted(changed-done) if not (set(g[n]['direct'])&(changed-done)))
            (dest/(n+'.lean')).write_bytes(find(n,'.lean').read_bytes())
            if (HERE/(n+'.patch')).is_file():
                subprocess.run(['patch','--silent','-p0','-i',HERE/(n+'.patch')],cwd=dest,check=True)
            build(n)
        run(sdk,tiers,dest,sdk/'leanchecker','WireHeader','StorageOwner','CutWire','PublicMain')
        rows={}
        for n in sorted(done):
            f=dest/(n+'.lean');arts=dest/(n+'.olean')
            direct=run(sdk,tiers,dest,sdk/'lean','--deps',f).splitlines()
            names=set()
            for a in map(Path,direct):
                for p in [dest,*tiers]:
                    if a.is_relative_to(p):names.add('.'.join(a.relative_to(p).with_suffix('').parts));break
            rows[n]={'source':sha(f),'olean':sha(arts),'physical':len(f.read_bytes().splitlines()),'direct':sorted(names)}
        def cost(roots):
            seen=set();todo=list(roots)
            while todo:
                n=todo.pop()
                if n not in seen:seen.add(n);todo.extend((rows.get(n) or g[n])['direct'])
            return [len(seen),sum((rows.get(n) or g[n])['physical'] for n in seen),sum(len(set((rows.get(n) or g[n])['direct'])) for n in seen)]
        result={'rebuilt':rows,'canonical':graph['roots'],'trial':{k:cost([k]) for k in graph['roots']}}
        if args.receipt:args.receipt.write_text(json.dumps(result,indent=2)+'\n')
        print(result['trial']['PublicMain'])
if __name__=='__main__':main()
