"""Replay the structural replacement on the frozen product and the retained parent proof."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
from materialize import HERE,upper

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def writegzip(path,data):
    path.write_bytes(gzip.compress(json.dumps(data,sort_keys=True,separators=(',',':')).encode(),mtime=0))

def replay(sdk,parents,inputs,work,record):
    prior=json.loads(gzip.decompress((HERE.parents[1]/'bindings.json.gz').read_bytes()))['graph']
    upper(work)
    env=os.environ|{'LEAN_PATH':':'.join(map(str,[work,*parents])),'PATH':f"{sdk}:{os.environ['PATH']}"}
    def run(*args,cwd=work):
        p=subprocess.run(args,env=env,cwd=cwd,capture_output=True,text=True)
        if p.returncode: raise RuntimeError(f'{args}: {p.stdout}{p.stderr}')
        return p.stdout.strip()
    graph={}
    def locate(n):
        rel=Path(*n.split('.')).with_suffix('.lean')
        return next(d/rel for d in [work,*parents] if (d/rel).exists())
    def bind(n):
        if n in graph:return
        f=locate(n)
        if f.parent==work:
            for line in f.read_text().splitlines():
                if line.startswith(('import ','public import ')):
                    name=line.split()[-1]
                    if (work/(name+'.lean')).exists():bind(name)
        deps=set()
        for line in run(sdk/'lean','--deps',f).splitlines():
            item=Path(line)
            for d in [work,*parents]:
                if item.is_relative_to(d):
                    deps.add('.'.join(item.relative_to(d).with_suffix('').parts))
                    break
        for dep in sorted(deps):bind(dep)
        if f.parent==work:
            opt='-DElab.async=false' if n=='Joined' else '-j1'
            run(sdk/'lean','-DwarningAsError=true',opt,'-o',n+'.olean',n+'.lean')
        row={'sha256':digest(f),'imports':sorted(deps),'lines':len(f.read_bytes().splitlines()),
             'facets':{e:digest(f.with_suffix(e)) for e in ['.olean','.olean.server','.olean.private','.ir'] if f.with_suffix(e).exists()}}
        if f.parent!=work: assert row==prior[n], ('parent binding',n)
        graph[n]=row
    for n in ['Patchelf.Main','Joined','JoinedCase','NameControl']:bind(n)
    def cost(g,nodes):
        seen=set()
        def visit(n):
            if n not in seen:
                seen.add(n)
                for m in g[n]['imports']:visit(m)
        for n in nodes:visit(n)
        return {'modules':len(seen),'lines':sum(g[n]['lines'] for n in seen),'edges':sum(len(g[n]['imports']) for n in seen)}
    roots=['Patchelf.Main','Joined']
    base,final=cost(prior,roots),cost(graph,roots)
    ledger=HERE/'bindings.json.gz'
    if record:writegzip(ledger,graph)
    else: assert graph==json.loads(gzip.decompress(ledger.read_bytes()))
    run(sdk/'leanchecker','--fresh','Joined')
    audit=(HERE.parent/'audit.template').read_text().replace('import WinnerCase','import Joined')
    (work/'Audit.lean').write_text(audit)
    evidence={'baseline':base,'structural':final,'audit':run(sdk/'lean','-DwarningAsError=true','Audit.lean')}
    names=['terminal-pht-file','object-135-2','object-135-3','object-136-1','object-144-1']
    results={}
    for name in names:
        src=inputs/name
        dest=work/(name+'.out')
        state=run(sdk/'lean','--run','JoinedCase.lean',src,dest)
        results[name]={'original':digest(src),'result':state,'output':digest(dest) if dest.is_file() else None}
    evidence['cases']=results
    real=work/'terminal-pht-file.out'
    old=inputs/'terminal-pht-file'
    data=bytearray(real.read_bytes())
    shoff,=struct.unpack_from('<Q',data,40)
    shnum,=struct.unpack_from('<H',data,60)
    symtab,=[struct.unpack_from('<Q',data,shoff+i*64+24)[0] for i in range(shnum)
            if struct.unpack_from('<I',data,shoff+i*64+4)[0]==11]
    data[symtab+48:symtab+52]=data[symtab+72:symtab+76]
    broken=work/'other-name';broken.write_bytes(data)
    evidence['changedSymbol']={digest(f):run(sdk/'lean','--run','NameControl.lean',old,f) for f in [real,broken]}
    receipt=HERE/'checked.json'
    if record:receipt.write_text(json.dumps(evidence,indent=2)+'\n')
    else:assert evidence==json.loads(receipt.read_bytes())
    print(json.dumps(evidence,indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('inputs',type=Path)
    p.add_argument('parents',nargs='+',type=Path)
    p.add_argument('--record',action='store_true')
    a=p.parse_args()
    with TemporaryDirectory(prefix='elf-gnu-site-proof-') as temp:
        replay(a.sdk.resolve(),[p.resolve() for p in a.parents],a.inputs.resolve(),Path(temp),a.record)
