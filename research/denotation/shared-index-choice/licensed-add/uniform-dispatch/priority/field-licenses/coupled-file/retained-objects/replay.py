"""Rebuild the coupled object proof on the authenticated coupled-file product and source proof."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from materialize import HERE, materialize

BASE = ['Patchelf.Main','PrefixPublication','CoupledFile']
END = ['ReadyVerdict']
CASES = ['PackageObjectCase','ReadyCase']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(sdk, product, proof, work, inputs, record):
    own = materialize(work)
    for name in CASES:
        (work/(name+'.lean')).write_bytes((HERE/(name+'.lean')).read_bytes())
    env = os.environ | {'PATH':f'{sdk}:{os.environ["PATH"]}', 'LEAN_PATH':f'{proof}:{work}:{product}'}
    def run(*args,cwd=work):
        return sp.check_output(args,env=env,cwd=cwd,text=True,stderr=sp.STDOUT)
    def locate(n):
        rel=Path(*n.split('.')).with_suffix('.lean')
        return next(p/rel for p in [proof,work,product] if (p/rel).is_file())
    def module(f):
        return next('.'.join(f.relative_to(p).with_suffix('').parts) for p in [proof,work,product] if f.is_relative_to(p))
    g={}
    def bind(n):
        if n in g: return
        f=locate(n)
        if f.parent==work:
            for line in f.read_text().splitlines():
                if line.startswith(('import ','public import ')):
                    dep=line.split()[-1]
                    if dep in own or dep in CASES:bind(dep)
        deps=[]
        for line in run(sdk/'lean','--deps',f).splitlines():
            p=Path(line)
            if any(p.is_relative_to(t) for t in [proof,work,product]):
                deps.append(module(p))
        for dep in deps:bind(dep)
        if f.parent==work:
            run(sdk/'lean','-DwarningAsError=true','-j1','-o',f.with_suffix('.olean').name,f.name)
        g[n]={'source':sha(f),'lines':len(f.read_bytes().splitlines()),'imports':list(dict.fromkeys(deps)),
              'facets':{e:sha(f.with_suffix(e)) for e in ['.olean','.olean.server','.olean.private','.ir'] if f.with_suffix(e).is_file()}}
    for n in BASE+END+CASES:bind(n)
    assert set(own)==set(n for n in g if locate(n).parent==work)-set(CASES)
    def cost(roots):
        s=set()
        def go(n):
            if n not in s:
                s.add(n)
                for k in g[n]['imports']:go(k)
        for n in roots:go(n)
        return [len(s),sum(g[n]['lines'] for n in s),sum(len(g[n]['imports']) for n in s)]
    sizes={'+'.join(rs):cost(rs) for rs in [['Patchelf.Main'],['PrefixPublication'],['CoupledFile'],['ObjectAcceptance'],['OriginalMismatch'],END,BASE,BASE+END,BASE+END+CASES]}
    graph={'cost':sizes,'modules':g}
    ledger=HERE/'bindings.json.gz'
    if record:
        ledger.write_bytes(gzip.compress(json.dumps(graph,sort_keys=True,separators=(',',':')).encode(),mtime=0))
    else:
        assert graph==json.loads(gzip.decompress(ledger.read_bytes())), 'binding mismatch'
    audit=(HERE/'audit.template').read_text().replace('import WinnerCase','import ReadyVerdict')
    (work/'Audit.lean').write_text(audit)
    evidence={'sdk':run(sdk/'lean','--version').strip(),'cost':sizes,
        'audit':run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip(),
        'kernel':run(sdk/'leanchecker','ReadyVerdict').strip()}
    if inputs:
        names=['terminal-pht-file','object-135-2','object-135-3','object-136-1','object-144-1']
        evidence['input']={n:sha(inputs/n) for n in names}
        evidence['objects']=run(sdk/'lean','--run','PackageObjectCase.lean',inputs/names[0]).splitlines()
        evidence['checked']=run(sdk/'lean','--run','ReadyCase.lean',*[inputs/n for n in names]).splitlines()
    if record:
        (HERE/'checked.json').write_text(json.dumps(evidence,indent=2)+'\n')
    else:
        expect=json.loads((HERE/'checked.json').read_bytes())
        assert all(expect[k]==v for k,v in evidence.items())
    print(json.dumps(evidence,indent=2))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['sdk','product','proof']:p.add_argument(k,type=Path)
    p.add_argument('--inputs',type=Path)
    p.add_argument('--record',action='store_true')
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='prefix-coupled-objects-') as w:
        execute(a.sdk.resolve(),a.product.resolve(),a.proof.resolve(),Path(w),
                a.inputs.resolve() if a.inputs else None,a.record)
