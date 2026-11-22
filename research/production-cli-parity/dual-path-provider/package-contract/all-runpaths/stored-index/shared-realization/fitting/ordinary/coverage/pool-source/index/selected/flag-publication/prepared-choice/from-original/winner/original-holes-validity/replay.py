"""Fresh-check the original-resource winner proof on the 599 normal product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
class_case = runpy.run_path(str(here.parent/'class-effect/replay.py'))
base = class_case['base']
repo = base['repo']
old_dir = here.parent/'class-effect'
old = json.loads(gzip.decompress((old_dir/'599-bindings.json.gz').read_bytes()))
parents = here.parents[2]
roots = ['ChoiceValidity', 'NoClassEffect', 'ClassWitness', 'LogCase', 'OriginalCase']

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sources(up,lo,root):
    class_case['sources'](up,lo,root,'599',old)
    stored=root/'stored';stored.mkdir()
    runpy.run_path(str(parents/'contract-domain/stored-restore/replay.py'))['stage'](stored)
    reuse=parents/'stored-check-reuse/checked-choice'
    for patch in [reuse/'clients/api.patch',reuse/'occurrence-dispatch/clients.patch']:
        subprocess.run(['patch','--quiet','-p1','-i',str(patch)],cwd=stored,check=True)
    for n in ['StoredEvidence','StoredPolicy','TrailerTransport','RestoreStored']:
        shutil.copyfile(stored/(n+'.lean'),up/(n+'.lean'))
    named=repo/'research/lean-api-audits/ordered-edit-observation/retag/empty-support'
    for n in ['FiniteTyped','WireValidation']:
        shutil.copyfile(named/(n+'.lean'),up/(n+'.lean'))
    subprocess.run(['patch','--quiet','-p0','-i',str(here/'source.patch')],cwd=up,check=True)
    for f in here.glob('*.lean'):shutil.copyfile(f,up/f.name)

def verify(sdk,product,donor=None,output=None,installed=None,full=False):
    ledger=repo/json.loads((old_dir/'results.json').read_text())['599']['nativeLedger']
    assert digest(ledger)=='23ac274eadb6ff2e786cba375a5f885733ec1b8f97ec3a07718d0be889bbbeaa'
    native=json.loads(gzip.decompress(ledger.read_bytes()))
    assert native['source']==base['revisions']['599']
    with tempfile.TemporaryDirectory(prefix='source-validity-') as directory:
        root=Path(directory); up=root/'proof';up.mkdir()
        lo=root/'lib';lo.mkdir()
        env=os.environ|dict(LEAN_PATH=f'{up}:{lo}',PATH=f"{sdk}:{os.environ['PATH']}")
        def run(*cmd,cwd=up):
            run = subprocess.run(cmd,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if run.returncode: raise RuntimeError(f'{cmd}: {run.stdout}')
            return run.stdout
        lean=sdk/'lean';strict=[lean,'-DwarningAsError=true','-DmaxHeartbeats=200000']
        assert 'version 4.29.1' in run(lean,'--version')
        (root/'version').write_bytes(base['parent']['base']['old']['git'](repo,base['revisions']['599'],'version'))
        for n,r in old.items():
            if not base['product'](n):continue
            rel=Path(*n.split('.')); stem=lo/rel;stem.parent.mkdir(exist_ok=True,parents=True)
            if n in native['modules']:
                normal=native['modules'][n]
                assert sorted(set(r['direct']))==sorted(set(normal['direct'])) and r['facets']==normal['facets'] and r['sourceSHA']==normal['sourceSHA'],n
            for ext,h in {'.lean':r['sourceSHA'],**r['facets']}.items():
                f=(product/rel).with_suffix(ext); assert digest(f)==h,(n,ext)
                stem.with_suffix(ext).symlink_to(f.resolve())
        sources(up,lo,root)
        g={}; rebuilt=[]; seen=set()
        def build(n):
            if n in g:return
            assert n not in seen,n
            seen.add(n)
            is_product=base['product'](n);home=lo if is_product else up
            rel=Path(*n.split('.')).with_suffix('.lean');src=home/rel
            if is_product:
                for child in old[n]['direct']:build(child)
            else:
                for child in re.findall(r'^(?:public )?import (?:all )?([\w.]+)',src.read_text(),re.MULTILINE):
                    if child in old or (up/(child+'.lean')).exists():build(child)
            deps=[]
            for line in run(lean,'--deps',rel,cwd=home).splitlines():
                p=Path(line)
                if p.is_relative_to(sdk.parent):continue
                tier=lo if p.is_relative_to(lo) else up
                deps.append('.'.join(p.relative_to(tier).with_suffix('').parts))
            assert all(k in g for k in deps), (n,deps)
            if is_product:
                assert old[n]['direct']==deps
                g[n]=old[n]
                return
            source=digest(src);record=old.get(n)
            borrowed=donor and record and source==record['sourceSHA'] and deps==record['direct'] and all(
                g[x]['facets']==old[x]['facets'] for x in deps)
            if borrowed:
                assert digest(donor/rel)==source,n
                for ext,h in record['facets'].items():
                    f=(donor/rel).with_suffix(ext);assert digest(f)==h,(n,ext)
                    src.with_suffix(ext).symlink_to(f.resolve())
            else:
                run(*strict,'-o',rel.with_suffix('.olean'),rel);rebuilt.append(n)
            facets={ext:digest(src.with_suffix(ext)) for ext in ('.olean','.ir','.olean.private','.olean.server')
                    if src.with_suffix(ext).is_file()}
            g[n]=dict(direct=deps,facets=facets,physical=len(src.read_text().splitlines()),sourceSHA=source)
        for n in roots:build(n)
        kernels=['ChoiceValidity','ReadWinner','ClassDecision','Repair','PreferredValid','NoClassEffect']
        for n in kernels:run(sdk/'leanchecker',n)
        template=(up/'Audit.lean').read_text()
        start=template.index('open Lean')
        audits={}
        for imports in ['ChoiceValidity NoClassEffect','ClassWitness','LogCase','OriginalCase']:
            (up/'Count.lean').write_text(''.join(f'import {n}\n' for n in imports.split())+'import Lean\n'+template[start:])
            audits[imports]=run(*strict,'Count.lean').strip()
        def cost(ns):
            names=set()
            def add(n):
                if n in names:return
                names.add(n)
                for k in g[n]['direct']:add(k)
            for n in ns:add(n)
            return dict(modules=len(names),physical=sum(g[n]['physical'] for n in names),
                        researchLines=sum(g[n]['physical'] for n in names if not base['product'](n)),
                        edges=sum(len(g[n]['direct']) for n in names))
        result=dict(roots=roots,kernels=kernels,audits=audits,
                    closure={label:cost(ns) for label,ns in [('added law',['ChoiceValidity']),
                    ('preserve class public',['ChoiceValidity','ClassPublic']),('matched pre-existing file clients',roots[:-1]),
                    ('with independent control',roots)]})
        if output is not None:
            (output/'599-bindings.json.gz').write_bytes(gzip.compress(json.dumps(g,sort_keys=True).encode(),mtime=0))
            (output/'checked.json').write_text(json.dumps(result,indent=2)+'\n')
        else:
            assert g==json.loads(gzip.decompress((here/'599-bindings.json.gz').read_bytes()))
            assert result==json.loads((here/'checked.json').read_text())
        run(*strict,'WpProbe.lean')
        if installed:
            runpy.run_path(str(here/'controls.py'))['check'](installed,root,run,lean,full)
        subprocess.run(['patch','--quiet','-p0','-i',str(here/'trailer-domain.patch')],cwd=up,check=True)
        broad={}
        for n in ('PreferredValid','ChoiceValidity'):
            run(*strict,'-o',n+'.olean',n+'.lean')
            broad[n]={k:digest(up/(n+k)) for k in ('.lean','.olean')}
        run(sdk/'leanchecker','ChoiceValidity')
        assert broad==json.loads((here/'trailer-bindings.json').read_text())
        print(json.dumps(result,indent=2));print('research sources compiled in this invocation:',len(rebuilt))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('--product',type=Path,required=True)
    p.add_argument('--proof-base',type=Path,help='optional hash-verified original class-effect proof prefix')
    p.add_argument('--record',type=Path,help='write fresh ledger in an empty output folder')
    p.add_argument('--installed',type=Path,help='also run the six file/chooser controls with original libzstd')
    p.add_argument('--endpoints',action='store_true',help='also run the longer source-hole endpoint controls')
    args=p.parse_args()
    if args.endpoints and not args.installed:p.error('--endpoints requires --installed')
    verify(args.sdk.resolve(),args.product.resolve(),args.proof_base.resolve() if args.proof_base else None,args.record,args.installed,args.endpoints)
