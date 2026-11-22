"""Verify the selected CleanValidity overlay against authenticated 74a + ordinary-move inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp
import sys
import tempfile

here=Path(__file__).resolve().parent
repo=next(p for p in here.parents if (p/'.git').exists())
pin='74a206848bb27d4897bb98225b56bb5916509916'
flat=['NativeHeaderFrame','DecodedFrame','CleanTyped','CleanBacking','CleanValidity','BackingControl','WireCases']
products=['Patchelf.Elf.Tactic.SpliceSimprocAttr','Patchelf.Elf.Tactic.SpliceSimproc','Patchelf.Elf.ByteRoundtrip']
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return json.loads(gzip.decompress(f.read_bytes()))
def prior(f):
    path=f.resolve().relative_to(repo)
    return json.loads(gzip.decompress(sp.check_output(['git','show',f'0762af0f552decb5321c30a8f25210e9033029eb:{path}'],cwd=repo)))
def path(n):return Path(*n.split('.')).with_suffix('.lean')

def sources(n):
    if n in products:
        return sp.check_output(['git','show',f'{pin}:lean/{path(n)}'],cwd=repo)
    if n in flat[:2]:
        ordinary=next(p for p in here.parents if p.name=='ordinary')
        return prior(ordinary/'command/sources.json.gz')[n]['text'].encode()
    return (here/path(n)).read_bytes()

def note_case(src,aliased=False):
    b=bytearray(src)
    off=64+4*56
    assert struct.unpack_from('<I',b,off)[0]==0x6474e551 and b[901564:901576]==bytes(12)
    address=(1045248+65536) if aliased else 901564
    struct.pack_into('<IIQQQQQQ',b,off,4,4,901564,address,address,12,12,4)
    return b

def measure(sdk,u,l):
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f'{u}:{l}'}
    baseline=prior(here.parent/'checked-move/bindings.json.gz')
    graph={}
    def visit(n):
        if n in graph:return
        f=u/path(n)
        if not f.is_file():f=l/path(n)
        assert f.is_file(),n
        actual=[]
        for dep in map(Path,sp.check_output([sdk/'lean','--deps',f],env=env,cwd=f.parent,text=True).splitlines()):
            parent=next((p for p in [u,l] if dep.is_relative_to(p)),None)
            if not parent:
                assert dep.is_relative_to(sdk.parent/'lib/lean'),dep
                continue
            m='.'.join(dep.relative_to(parent).with_suffix('').parts)
            visit(m)
            actual.append(m)
            assert sha(dep)==graph[m]['facets']['.olean'],(n,m)
        facets={x:sha(f.with_suffix(x)) for x in ['.olean','.olean.private','.olean.server','.ir'] if f.with_suffix(x).is_file()}
        row={'sourceSHA':sha(f),'physical':len(f.read_bytes().splitlines()),'direct':list(actual),'facets':facets}
        if n in flat+products:assert f.read_bytes()==sources(n),n
        else:assert baseline[n]==row,(n,row,baseline[n])
        graph[n]=row
    visit('WireCases')
    visit('BackingControl')
    def costs(roots):
        seen=set()
        def walk(n):
            if n in seen:return
            seen.add(n)
            for m in graph[n]['direct']:walk(m)
        for n in roots:walk(n)
        return {'modules':len(seen),'physical':sum(graph[n]['physical'] for n in seen),
                'direct':sum(len(graph[n]['direct']) for n in seen)}
    c={n:costs([n]) for n in ['CheckedMove','CleanInput','CleanTyped','CleanBacking','CleanValidity','WireCases','BackingControl']}
    c['union incl. probes']=costs(['WireCases','BackingControl'])
    return graph,c

def audit_text(names):
    body="""import WireCases
import Lean
open Lean Elab Command
run_cmd do
  let owners : List String := OWNERS
  let env ← getEnv
  let mut count := 0
  for (decl,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    if owners.contains env.header.moduleNames[idx.toNat]!.toString then
      let ax ← collectAxioms decl
      if ax.any (fun n => ![`propext,`Quot.sound,`Classical.choice].contains n) then
        throwError "nonstandard axiom {decl} {ax}"
      count := count+1
  logInfo m!"audited {count} declarations"
"""
    return body.replace("OWNERS",json.dumps(sorted(n for n in names if not n.startswith(('Patchelf.','Cli.')))))

def replay(args):
    sdk=args.sdk.resolve()
    assert "version 4.29.1, aarch64-unknown-linux-gnu, commit f72c35b3f637c8c6571d353742168ab66cc22c00" in sp.check_output([sdk/"lean","--version"],text=True)
    expected=read(here/'bindings.json.gz')
    baseline=prior(here.parent/'checked-move/bindings.json.gz')
    with tempfile.TemporaryDirectory(prefix='moved-typed-wire-') as t:
        w=Path(t);u=w/'research';l=w/'base';u.mkdir();l.mkdir()
        for n,rec in expected.items():
            rel=path(n)
            if n in flat+products:
                f=(l if n in products else u)/rel;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(sources(n))
            else:
                f=l/rel;f.parent.mkdir(parents=True,exist_ok=True)
                q=next((p.resolve()/rel for p in args.base if (p/rel).is_file() and sha(p/rel)==rec['sourceSHA']),None)
                assert q is not None and baseline[n]==rec,n
                shutil.copyfile(q,f)
                for ext,digest in rec['facets'].items():
                    dep=q.with_suffix(ext)
                    assert sha(dep)==digest,(n,ext)
                    shutil.copyfile(dep,f.with_suffix(ext))
            assert sha(f)==rec['sourceSHA'],n
        env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f'{u}:{l}'}
        def run(*cmd,cwd=u):return sp.check_output(cmd,env=env,cwd=cwd,text=True)
        for n in products+flat:
            root=l if n in products else u;f=path(n)
            log=run(sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f,cwd=root)
            assert 'warning:' not in log
        graph,cost=measure(sdk,u,l)
        assert graph==expected
        for n in ['CleanValidity','WireCases','BackingControl']:run(sdk/'leanchecker',n)
        audit=u/'Audit.lean';audit.write_text(audit_text(graph));print(run(sdk/'lean','-DwarningAsError=true',audit))
        print(json.dumps(cost))
        if args.zstd:
            src=args.zstd.resolve();b=src.read_bytes();assert sha(src)==json.loads((here/'results.json').read_text())['installed']
            note=w/'note';note.write_bytes(note_case(b))
            args2=[src]+([args.suffix.resolve()] if args.suffix else [])+[note]
            out=w/'outputs';out.mkdir();expected_cases=json.loads((here/'results.json').read_text())['examples']
            output=run(sdk/'lean','-DwarningAsError=true','--run',u/'WireCases.lean','--save',out,*args2)
            assert output.count('validation=Except.ok true')==len(args2)
            print(output)
            alias=w/'aliased';alias.write_bytes(note_case(b,True))
            negative=run(sdk/'lean','--run',u/'WireCases.lean','--save',out,alias)
            assert 'native=Except.ok 1103584' in negative and 'mapped NOTE bytes changed' in negative
            backing=run(sdk/'lean','--run',u/'WireCases.lean','--backing',src)
            assert 'sectionFileOutsidePtLoad 4' in backing and 'new pool needs a covering LOAD' in backing
            for source in [*args2,alias]:
                ref=next(r for r in expected_cases if r['source']==sha(source))
                assert sha(out/source.name)==ref['ordinary_and_selected'], source

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--sdk',required=True,type=Path)
    p.add_argument('--base',required=True,action='append',type=Path);p.add_argument('--zstd',type=Path);p.add_argument('--suffix',type=Path)
    replay(p.parse_args())
