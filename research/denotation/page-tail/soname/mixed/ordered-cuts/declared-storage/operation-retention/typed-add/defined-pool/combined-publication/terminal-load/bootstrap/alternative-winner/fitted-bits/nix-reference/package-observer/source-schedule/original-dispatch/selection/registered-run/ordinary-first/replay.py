"""Rebind the registered Run and ordinary Main to one pre-commit refusal continuation."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
sys.dont_write_bytecode=True
from cases import HERE, PARENT, DISPATCH, digest, exercise

BUILT=['Patchelf.CLI.Flags','Patchelf.Main','Apply','WindowPolicy','Run','TypedRun','OrdinaryChoice']
ROOTS=['Patchelf.Main','Run','TypedRun','OrdinaryChoice']

def closure(records,roots):
    seen=set()
    pending=list(roots)
    while pending:
        n=pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(records[n]['direct'])
    return seen

def check(sdk,parent,work,inspect=False):
    joined=json.loads(gzip.decompress((HERE.parents[1]/'bindings.json.gz').read_bytes()))
    parent_rows=joined['modules']|json.loads((HERE.parent/'verified.json').read_text())['bindings']['addedLeaves']
    assert digest((sdk/'lean').read_bytes())==json.loads(gzip.decompress((PARENT['READER']/'bindings.json.gz').read_bytes()))['sdk']
    lower=closure(parent_rows,['Run','Patchelf.Main'])
    rows={n:parent_rows[n] for n in lower}
    product=work/'lean';product.mkdir()
    version=sp.check_output(['git','-C',HERE,'show','15113183:version'])
    (work/'version').write_bytes(version)
    for n,r in rows.items():
        rel=Path(*n.split('.'))
        src=parent/rel.with_suffix('.lean')
        target=product/rel.with_suffix('.lean')
        target.parent.mkdir(parents=True,exist_ok=True)
        if src.is_file():
            assert digest(src.read_bytes())==r['source']
            if n in BUILT: shutil.copyfile(src,target)
        for ext,h in r['facets'].items():
            f=parent/rel.with_suffix(ext)
            assert digest(f.read_bytes())==h,(n,ext)
            if n in BUILT:continue
            try: os.link(f.resolve(),product/rel.with_suffix(ext))
            except OSError: shutil.copyfile(f,product/rel.with_suffix(ext))
    env=os.environ|{'LEAN_PATH':str(product),'PATH':str(sdk)+':'+os.environ['PATH']}
    sp.run(['patch','-s','-p1','-i',HERE/'choice.patch'],cwd=product,check=True)
    shutil.copyfile(DISPATCH/'TypedRun.lean',product/'TypedRun.lean')
    shutil.copyfile(HERE/'OrdinaryChoice.lean',product/'OrdinaryChoice.lean')
    for n in BUILT:
        rel=Path(*n.split('.')); f=product/rel.with_suffix('.lean')
        sp.run([sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')],
               cwd=product,env=env,check=True)
        deps=sp.check_output([sdk/'lean','--deps',rel.with_suffix('.lean')],cwd=product,env=env,text=True).splitlines()
        direct=sorted({'.'.join(Path(x).relative_to(product).with_suffix('').parts) for x in deps if Path(x).is_relative_to(product)})
        fs={ext:digest(g.read_bytes()) for ext in ('.olean','.olean.server','.olean.private','.ir') if (g:=f.with_suffix(ext)).is_file()}
        rows[n]=dict(source=digest(f.read_bytes()),physical=len(f.read_bytes().splitlines()),direct=direct,facets=fs)
    for n in ROOTS:sp.run([sdk/'leanchecker',n],cwd=product,env=env,check=True)
    def cost(roots):
        ns=closure(rows,roots)
        return [len(ns),sum(rows[n]['physical'] for n in ns),sum(len(rows[n]['direct']) for n in ns)]
    bindings={'changedAndTest':{n:rows[n] for n in BUILT},'cost':{n:cost([n]) for n in ROOTS}|{'union':cost(ROOTS)}}
    results=exercise(sdk,product,work)
    if inspect:
        import runpy
        observe=runpy.run_path(str(HERE/'observations.py'))['observe']
        assert observe(sdk,product,work,results['commands'])==json.loads((HERE/'observations.json').read_text())
    return bindings,results

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('sdk',type=Path);ap.add_argument('registered_typed',type=Path)
    ap.add_argument('--observations',action='store_true')
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='ordinary-precommit-') as tmp:
        b,r=check(a.sdk.resolve(),a.registered_typed.resolve(),Path(tmp),a.observations)
    assert b==json.loads((HERE/'bindings.json').read_text())
    assert r==json.loads((HERE/'outcomes.json').read_text())
    print('PASS seven strict modules, four kernels, 40 registered/default/fault controls')
if __name__=='__main__':main()
