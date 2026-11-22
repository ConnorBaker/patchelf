"""Recompile the consumer equations using their recorded exact normal source/facets."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'research/current-plan.json').is_file())
GENERIC=next(REPO.glob('research/**/product-7a3a11569/generic-repair/replay.py'))
sys.path.insert(0,str(GENERIC.parent))
generic=runpy.run_path(str(GENERIC))
trans=GENERIC.parent.parent/'proof-transport'
read=lambda p:json.loads(gzip.decompress(p.read_bytes()))

def at(rev,path):
    return subprocess.check_output(['git','-C',REPO,'show',rev+':'+str(path)])

def restore(work,root,graph,donor):
    info=read(HERE/'origins.json.gz');base=work/'evidence';base.mkdir();(base/'lib').symlink_to(donor)
    generic['prepare'](base)
    old=read(trans/'bindings.json.gz')['sources'];idx=old['class']|old['structural']
    preferred=base/idx['PreferredValid']/'PreferredValid.lean'
    change=(GENERIC.parent/'joined.patch').read_text();diff=change[change.index('--- PreferredValid.lean'):]
    subprocess.run(['patch','--quiet','-p0'],input=diff,cwd=preferred.parent,text=True,check=True)
    for n,r in graph.items():
        rel=generic['source_path'](n);out=root/rel;out.parent.mkdir(parents=True,exist_ok=True)
        recipe=info['origins'].get(r['sourceSHA'])
        if recipe is None:
            for ext,h in {'.lean':r['sourceSHA'],**r['facets']}.items():
                p=(donor/rel).with_suffix(ext);assert generic['sha'](p)==h,(n,ext)
                generic['copy'](p,out.with_suffix(ext))
            continue
        if 'oldValidator' in recipe:
            raw=at('599b3eb9f277862141b622ebf01ae853291d749c','lean/Patchelf/Elf/Validate.lean').decode()
            text=raw[raw.index('def validateElfFileWithSupport'):raw.index('/-- Decidable loadability predicate')]
            out.write_text('import Patchelf.Elf.Validate\nnamespace Patchelf.Elf.BeforeValidation\n'+text+'end Patchelf.Elf.BeforeValidation\n')
        elif 'product' in recipe:out.write_bytes(at('3e473afcfd361dc43eea17ae489b2db0a63924bc',Path('lean')/recipe['product']))
        elif 'packet' in recipe:out.write_bytes((HERE/recipe['packet']).read_bytes())
        elif 'new' in recipe:out.write_text(recipe['source'])
        elif 'base' in recipe:out.write_bytes((base/idx[n]/recipe['base']).read_bytes())
        else:out.write_bytes(at(info['commit'],recipe['git']))
        if 'delta' in recipe:
            subprocess.run(['patch','--quiet',out],input=recipe['delta'],text=True,check=True)
        assert generic['sha'](out)==r['sourceSHA'],n

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path);p.add_argument('--product',required=True,type=Path)
    p.add_argument('--view',choices=['actual','covered','cework'],default='actual')
    p.add_argument('--inputs',type=Path,help='directory containing 40,43,96,529 from public.json; replay those source controls')
    args=p.parse_args();sdk=args.sdk.resolve();donor=args.product.resolve()
    graph=read(HERE/'graphs.json.gz')[args.view]
    record=json.loads((HERE/'record.json').read_text());ledger=HERE/record['nativeLedger']
    assert generic['sha'](ledger)==record['nativeLedgerSHA']
    normal=read(ledger);assert generic['sha'](sdk/'lean')==normal['sdk']['lean']
    with tempfile.TemporaryDirectory(prefix='patchelf-continuity-') as temporary:
        w=Path(temporary);l=w/args.view;l.mkdir()
        restore(w,l,graph,donor)
        (w/'version').write_bytes(at('3e473afcfd','version'))
        generic['build'](l,sdk,graph,normal['modules'],w)
        roots={'actual':['ClassPublic','NoClassEffect','ChoiceValidity','SeparateValidity','PublicValidation'],
               'covered':['ChoiceValidity','OriginalCover','CoverCase'],'cework':['ClassPublic','NoClassEffect','ChoiceValidity']}
        generic['invoke'](l,sdk,sdk/'leanchecker',*roots[args.view])
        generic['invoke'](l,sdk,sdk/'lean',*generic['FLAGS'],HERE/'MaskLaw.lean')
        if args.inputs:
            assert args.view=='actual'
            for n,r in json.loads((HERE/'public.json').read_text()).items():
                f=args.inputs/n;assert generic['sha'](f)==r['source']
                dest=w/(n+'.out')
                out=generic['invoke'](l,sdk,sdk/'lean',*generic['FLAGS'],'--run',l/'OriginalCase.lean',f,r['request'],dest)
                assert out.strip()==r['stdout']
                assert ({'issued':generic['sha'](dest)} if dest.is_file() else {})==r['files']
        print(f'{args.view}: {len(graph)} verified modules and all selected kernels')
if __name__=='__main__':main()
