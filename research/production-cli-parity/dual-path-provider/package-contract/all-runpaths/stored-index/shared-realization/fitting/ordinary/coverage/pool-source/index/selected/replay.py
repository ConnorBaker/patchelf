"""Verify and rebuild the selected staged mover source law. No native build."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
index = here.parent
parent = index.parent
other = parent.parent/'pool-one-write'
repo = Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
revision = '18a66998a1b8d61f3160bc915ffd7a15ab8a8758'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(oid): return sp.check_output(['git','cat-file','blob',oid],cwd=repo,text=True)
def module(path, name):
    spec = importlib.util.spec_from_file_location(name,path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result
old = module(parent/'schedule.py','first_schedule')
append = module(index/'schedule.py','index_schedule')
single = module(other/'lean/generate.py','single_schedule')
variants = module(index/'alias.py','original_alias')
watch = module(other/'lean/watch.py','shadow_alias')

def product(n): return n.startswith(("Patchelf.","Cli."))

def sources(d,prod):
    m=(prod/'Patchelf/Elf/MappedPathSet.lean').read_text()
    old.generate(m,d/'Schedule.lean')
    s=blob('cfb31c8a5d56a30571e7fef3395ae3bd4171a711').replace('import ImportReadings','import Names').replace(' VersionSupport.PoolRecords','')
    (d/'Symbols.lean').write_text(s.replace('((StringTable.mk pool).appendPathBytes text).bytes','(pool ++ text)').replace('appends (StringTable.mk pool) text _ v hv','Research.ProductionInsertion.retained_pool_read pool text _ v hv'))
    (d/'IndexSchedule.lean').write_text(append.make(m))
    (d/'CountedPrefix.lean').write_text(blob('c18bb12d8dceda16490abde23036c4689c078144'))
    (d/'Owners.lean').write_text(single.owners(m).replace('import SingleSource\n','').replace('namespace SingleSource','namespace StageOwners').replace('end SingleSource','end StageOwners'))
    (d/'NameCore.lean').write_text(blob('024f7084541c462fd61d0252bd7b1b27f57e87ce'))
    acq=other/'object-support/mapped-counts/Acquire.lean'
    (d/'Acquire.lean').write_text('\n'.join(s for s in acq.read_text().splitlines() if not s.startswith('set_option'))+'\n')
    for name in ['Link','Names','Placed','Observer','World','Source']:
        shutil.copyfile(parent/(name+'.lean'),d/(name+'.lean'))
    for name in ['IndexByte','IndexInput','PrepFootprint','AppendIndex','IndexSource']:
        shutil.copyfile(index/(name+'.lean'),d/(name+'.lean'))
    rem = module(here/'remaining.py','remaining_at_flags')
    flags=prod/'Patchelf/CLI/Flags.lean'
    (d/'Remaining.lean').write_text(rem.continuation(flags.read_text()))
    for name in ['FlagGate','FlagCases','StageWindow','StageFresh','StageOwners','RawSuccess','TargetSupport','SelectedCases','Audit']:
        shutil.copyfile(here/(name+'.lean'),d/(name+'.lean'))

def density(graph,root):
    needed=set()
    def visit(n):
        if n not in needed:
            needed.add(n)
            for dep in graph[n]['direct']: visit(dep)
    visit(root)
    return dict(modules=len(needed),physical=sum(graph[n]['physical'] for n in needed),
                pairs=sum(len(set(graph[n]['direct'])) for n in needed),
                imports=sum(len(graph[n]['direct']) for n in needed))

def replay(a):
    sdk=a.sdk.resolve()
    tag='-74' if a.selection=='74' else ''
    sealed=json.loads(gzip.decompress((here/f'bindings{tag}.json.gz').read_bytes()))
    known=json.loads((here/f'results{tag}.json').read_text())
    revision=known['revision']
    with tempfile.TemporaryDirectory(prefix='staged-source-') as tmp:
        d=Path(tmp); upper=d/'upper';upper.mkdir()
        lower=a.product.resolve() if a.product else d/'lower'
        if not a.product: lower.mkdir()
        env=os.environ|dict(LEAN_PATH=f'{upper}:{lower}',PATH=f'{sdk}:{os.environ["PATH"]}')
        def run(*cmd,cwd=upper):
            return sp.check_output(cmd,cwd=cwd,env=env,text=True)
        def verify(name,where,build):
            f=where/Path(*name.split('.')); src=f.with_suffix('.lean')
            r=sealed[name]
            assert sha(src)==r['sourceSHA'],name
            if name.startswith('Cli.'):
                cli=a.cli or repo/'lean/.lake/packages/Cli'
                assert src.read_bytes()==sp.check_output(['git','show','7802da01beb530bf051ab657443f9cd9bc3e1a29:'+str(src.relative_to(where))],cwd=cli),name
            elif name.startswith('Patchelf.'):
                assert src.read_bytes()==sp.check_output(['git','show',revision+':lean/'+str(src.relative_to(where))],cwd=repo),name
            if build:
                run(sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean').relative_to(where),src.relative_to(where),cwd=where)
            for e,h in r['facets'].items():
                assert f.with_suffix(e).is_file(),(name,e)
                if a.product: assert sha(f.with_suffix(e))==h,(name,e)
            deps=run(sdk/'lean','--deps',src,cwd=where).splitlines()
            resolved=[str(Path(x).relative_to(p).with_suffix('')).replace('/','.') for x in deps for p in (upper,lower) if Path(x).is_relative_to(p)]
            assert sorted(resolved)==sorted(r['direct']),(name,resolved)
            assert all(any(Path(x).is_relative_to(p) for p in (upper,lower,sdk.parent)) for x in deps),name
        ordered=[]
        def visit(n):
            if n not in ordered:
                for dep in sealed[n]['direct']: visit(dep)
                ordered.append(n)
        visit('Audit')
        visit('FlagCases')
        if not a.product: (d/'version').write_bytes(sp.check_output(['git','show',revision+':version'],cwd=repo))
        for n in ordered:
            if product(n):
                if not a.product:
                    f=lower/Path(*n.split('.')).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True)
                    if n.startswith('Cli.'):
                        cli=a.cli or repo/'lean/.lake/packages/Cli'
                        key='7802da01beb530bf051ab657443f9cd9bc3e1a29:'+str(f.relative_to(lower))
                        f.write_bytes(sp.check_output(['git','show',key],cwd=cli))
                    else:
                        f.write_bytes(sp.check_output(['git','show',revision+':lean/'+str(f.relative_to(lower))],cwd=repo))
                verify(n,lower,not a.product)
        sources(upper,lower)
        for n in ordered:
            if not product(n):verify(n,upper,True)
        # --fresh replays the entire transitive environment. These two mains
        # are separate modules because they both define a Lean executable entry.
        for root in ['SelectedCases','FlagCases']:
            run(sdk/'leanchecker','--fresh',root)
        for root,counts in known['closures'].items():
            assert density(sealed,root)==counts
        audit=run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()
        assert audit==known['audit']
        ac=upper/'AuditCases.lean'
        ac.write_text((upper/'Audit.lean').read_text().replace('import SelectedCases\nimport FlagGate','import FlagCases'))
        assert run(sdk/'lean','-DwarningAsError=true',ac.name).strip()==known['auditCases']
        cases=a.case or list(known['cases'])
        for case in cases:
            v=known['cases'][case]; src=a.libs.resolve()/v['file'];out=d/(case+'.out')
            if case in ['low','high','dangling','shadow']:
                inp=d/case
                if case=='dangling':variants.dangling(src,inp)
                elif case=='shadow':inp.write_bytes(watch.ordered_shadow(src.read_bytes()))
                else:variants.alias(src,inp,0 if case=='low' else 7)
                src=inp
            assert sha(src)==v['inputSHA']
            runner=['FlagCases.lean'] if v['mode']=='flags' else ['SelectedCases.lean',v['mode']]
            observed=run(sdk/'lean','-DwarningAsError=true','--run',*runner,src,out).strip()
            if 'cleanupSHA' in v: assert sha(Path(str(out)+'.clean'))==v['cleanupSHA']
            assert observed==v['observed'],(case,observed)
            assert (sha(out) if out.exists() else None)==v['outputSHA'],case
            print(case,observed,flush=True)
        print(audit)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('libs',type=Path)
    p.add_argument('--product',type=Path,help='flat selected product source/facets; omit to rebuild the Lean proof dependencies')
    p.add_argument('--selection',choices=['18a','74'],default='18a')
    p.add_argument('--cli',type=Path,help='Lean Cli Git clone containing 7802da01; defaults to the local Lake package')
    p.add_argument('--case',action='append',help='run a single named fixture; repeat for several')
    replay(p.parse_args())
