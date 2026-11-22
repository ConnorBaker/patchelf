"""Rebuild the singleton original-hole law against the normal 599 source graph."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent/'original-holes-validity'
PARENT = runpy.run_path(str(PREVIOUS/'replay.py'))
BASE = PARENT['base']
OLD = json.loads(gzip.decompress((PREVIOUS/'599-bindings.json.gz').read_bytes()))
SHAPE = HERE.parent/'restored-header/null-shape'
ROOTS = ['OriginalCover','NoClassEffect','ClassWitness','LogCase','OriginalCase','CoverCase','Examine']
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(sdk,product,donors,record,controls,extra=None,multiple=False):
    packet=HERE/"multiple" if multiple else HERE
    previous=json.loads(gzip.decompress((HERE/"599-bindings.json.gz").read_bytes())) if multiple else OLD
    with tempfile.TemporaryDirectory(prefix='restored-599-replay-') as tmp:
        root=Path(tmp); upper=root/'proof';upper.mkdir(); lower=root/'lib';lower.mkdir()
        def run(*command,cwd=upper):
            p=subprocess.run(command,cwd=cwd,env=os.environ|dict(LEAN_PATH=f'{upper}:{lower}',PATH=f"{sdk}:{os.environ['PATH']}"),
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if p.returncode:raise RuntimeError(f'{command}: {p.stdout}')
            return p.stdout.strip()
        lean=sdk/'lean';strict=[lean,'-DwarningAsError=true','-DmaxHeartbeats=200000']
        assert 'version 4.29.1' in run(lean,'--version')
        native=PARENT['repo']/json.loads((HERE.parent/'class-effect/results.json').read_text())['599']['nativeLedger']
        assert sha(native)=='23ac274eadb6ff2e786cba375a5f885733ec1b8f97ec3a07718d0be889bbbeaa'
        build=json.loads(gzip.decompress(native.read_bytes()))
        assert build['source']==BASE['revisions']['599']
        for n,b in OLD.items():
            if not BASE['product'](n): continue
            rel=Path(*n.split('.'));stem=lower/rel;stem.parent.mkdir(exist_ok=True,parents=True)
            if n in build['modules']:
                check=build['modules'][n]
                assert all(check[k]==b[k] for k in ('sourceSHA','facets')) and sorted(set(check['direct']))==sorted(set(b['direct'])),n
            for ext,h in {'.lean':b['sourceSHA'],**b['facets']}.items():
                f=(product/rel).with_suffix(ext);assert sha(f)==h,(n,ext);stem.with_suffix(ext).symlink_to(f.resolve())
        PARENT['sources'](upper,lower,root)
        for f in (SHAPE/'RestoreNull.lean',SHAPE/'growth/RestoreGrow.lean',SHAPE/'growth/framed/FramedGrowth.lean',*HERE.glob('*.lean')):
            shutil.copyfile(f,upper/f.name)
        for f in sorted(HERE.glob('*.patch')):run('patch','--quiet','-p0','-i',f)
        (root/'version').write_bytes(BASE['parent']['base']['old']['git'](PARENT['repo'],BASE['revisions']['599'],'version'))
        if multiple:
            for f in packet.glob('*.lean'):shutil.copyfile(f,upper/f.name)
            run('patch','--quiet','-p0','-i',packet/'application.patch')
        graph={};changed=set()
        def visit(n):
            if n in graph:return
            prod=BASE['product'](n);tier=lower if prod else upper
            rel=Path(*n.split('.')).with_suffix('.lean');f=tier/rel;source=sha(f);old=previous.get(n)
            refs=old['direct'] if prod else re.findall(r'^(?:public )?import (?:all )?([\w.]+)',f.read_text(),re.MULTILINE)
            for k in refs:
                if k in OLD or (upper/(k+'.lean')).exists():visit(k)
            deps=[]
            for line in run(lean,'--deps',rel,cwd=tier).splitlines():
                p=Path(line)
                if p.is_relative_to(sdk.parent):continue
                t=lower if p.is_relative_to(lower) else upper
                deps.append('.'.join(p.relative_to(t).with_suffix('').parts))
            assert all(k in graph for k in deps),(n,deps)
            if prod:
                assert old['direct']==deps,n
                graph[n]=old;return
            stable=old and old['sourceSHA']==source and old['direct']==deps and not changed.intersection(deps)
            donor=next((d for d in donors if stable and (d/rel).exists() and sha(d/rel)==source and
                        all((d/rel).with_suffix(e).is_file() and sha((d/rel).with_suffix(e))==h for e,h in old['facets'].items())),None)
            if donor:
                for e in old['facets']:shutil.copyfile((donor/rel).with_suffix(e), f.with_suffix(e))
            else:
                run(*strict,'-o',rel.with_suffix('.olean'),rel)
            if not stable:changed.add(n)
            facets={e:sha(f.with_suffix(e)) for e in ['.olean','.ir','.olean.private','.olean.server'] if f.with_suffix(e).is_file()}
            if stable:assert facets==old['facets'],n
            graph[n]=dict(direct=deps,sourceSHA=source,physical=len(f.read_text().splitlines()),facets=facets)
        for n in ROOTS:visit(n)
        for n in ['OriginalCover','ChoiceValidity','StoredRestore','RetainLoops' if multiple else 'Restoration','FramedGrowth','RestoreGrow','RestoreNull']:
            run(sdk/'leanchecker',n)
        template=(upper/'Audit.lean').read_text().split('open Lean',1)[1]
        groups=['OriginalCover NoClassEffect','CoverCase','Examine']
        audits={}
        for g in groups:
            (upper/'Count.lean').write_text(''.join(f'import {n}\n' for n in g.split())+'import Lean\nopen Lean'+template)
            audits[g]=run(*strict,'Count.lean')
        def cost(ns):
            found=set()
            def add(n):
                if n not in found:
                    found.add(n)
                    for k in graph[n]['direct']:add(k)
            for n in ns:add(n)
            return dict(modules=len(found),physical=sum(graph[k]['physical'] for k in found),
                        edges=sum(len(graph[k]['direct']) for k in found),
                        researchLines=sum(graph[k]['physical'] for k in found if not BASE['product'](k)))
        result=dict(source=build['source'],sdk=run(lean,'--version'),audits=audits,changed=sorted(changed),
                    costs={k:cost(ns) for k,ns in [('law',['ChoiceValidity']),('executable original',ROOTS[:1]),
                      ('preserve class public',['OriginalCover','ClassPublic']),('matched pre-existing file clients',ROOTS[:4]),
                      ('with independent control',ROOTS[:5]),('all including case observers',ROOTS)]})
        if record:
            (record/'599-bindings.json.gz').write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
            (record/'checked.json').write_text(json.dumps(result,indent=2)+'\n')
        else:
            assert graph==json.loads(gzip.decompress((packet/'599-bindings.json.gz').read_bytes()))
            assert result==json.loads((packet/'checked.json').read_text())
        if controls:runpy.run_path(str(packet/'controls.py'))['check'](controls,root,run,lean,record)
        if extra:extra(root,upper,lower,run,graph)
        print(json.dumps(result))
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('sdk',type=Path);a.add_argument('--product',required=True,type=Path)
    a.add_argument('--donor',action='append',default=[],type=Path);a.add_argument('--record',type=Path);a.add_argument('--installed',type=Path);a.add_argument('--all-intervals',action='store_true')
    o=a.parse_args();verify(o.sdk.resolve(),o.product.resolve(),[p.resolve() for p in o.donor],o.record,o.installed,multiple=o.all_intervals)
