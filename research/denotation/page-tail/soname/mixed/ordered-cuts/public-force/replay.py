"""Rebind the earlier constructive winners and wire validators to the ordered cut."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == 'research')
PREV = RESEARCH/'denotation/page-tail/typed/product-case77/masked-section-layout/public-contracts/whole-string-successor/product-75e'
prior = runpy.run_path(str(PREV/'replay.py'))
read, utils = prior['read'], prior['utils']
NORMAL_SHA = '7287c130ca8e8ab5e591395faa98242dffb566893d881432fec750123dfb0982'
roots = {'actual':['ChoiceValidity','ClassPublic','NoClassEffect','SeparateValidity','PublicValidation'],
         'covered':['ChoiceValidity','OriginalCover','CoverCase']}


def historical(work, stage, sdk):
    control = read(HERE/'controls.json.gz')
    originals = read(RESEARCH/'denotation/page-tail/activated/source-contract/originals.json.gz')
    for key, data in originals.items():
        (work/key).write_bytes(base64.b64decode(data))
    runpy.run_path(str(HERE.parent/'fixtures.py'))['make'](work)
    interp = bytearray((work/'basic').read_bytes())
    assert interp[696:704] == b'.got.plt'
    interp[696:704] = b'.interp\0'
    (work/'interp').write_bytes(interp)
    # Former was an optional 3e/75e comparator; recover its historical source.
    old = read(PREV/'bindings.json.gz')['actual']['Former']
    src = PREV.parent/'Former.lean'
    assert utils['sha'](src) == old['sourceSHA']
    utils['copy'](src,work/'Former.lean')
    utils['invoke'](work,sdk,sdk/'lean',*utils['FLAGS'],'-o','Former.olean','Former.lean',extra=stage)
    def run(name, case, operand, old_sha, expected):
        inp = work/case
        dest = work/name
        output = utils['invoke'](work,sdk,sdk/'lean',*utils['FLAGS'],'--run',HERE/'Winners.lean',inp,operand,dest,extra=stage)
        assert output.strip() == expected
        for file, sha in old_sha.items():
            suffix = file[file.index('.'):] if file.startswith('public.') else ''
            if file.startswith('public'):
                actual = Path(str(dest)+suffix)
            else:
                actual = work/file
            assert utils['sha'](actual) == sha
    for key,r in control['historicalSourceControls'].items():
        case = 'nix' if key=='nixShort' else key
        assert utils['sha'](work/case)==r['sourceSHA']
        run(key+'.dest',case,r['request'],r['files'],r['stdout'])
    for label, row in control['widths'].items():
        case,width = label.split('/')
        run('grid-'+case+width,case,row['request'],row['sha256'],row['stageOutcomes'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path)
    parser.add_argument('normal',type=Path,help='flat authenticated normal source and facets')
    parser.add_argument('ledger',type=Path)
    parser.add_argument('--view',choices=roots,default='actual')
    parser.add_argument('--inputs',type=Path,help='replay four earlier package controls and mapped NOTE, or populated holes')
    parser.add_argument('--typed-controls',action='store_true',help='also exercise archived typed and newly admitted sources')
    parser.add_argument('--source-only',action='store_true',help='only reconstruct and check exact source and normal facets')
    args = parser.parse_args()
    sdk, donor = args.sdk.resolve(), args.normal.resolve()
    assert utils['sha'](args.ledger)==NORMAL_SHA
    norm = read(args.ledger)
    assert utils['sha'](sdk/'lean')==norm['sdk']['lean']
    graph = read(HERE/'bindings.json.gz')[args.view]
    old = read(PREV/'bindings.json.gz')[args.view]
    with tempfile.TemporaryDirectory(prefix='patchelf-ordered-force-') as tmp:
        work = Path(tmp)
        stage = work/args.view
        stage.mkdir()
        upper = {n:r for n,r in old.items() if n in graph and n not in norm['modules']}
        prior['restore'](work,stage,args.view,upper,norm['modules'],donor)
        if args.view=='actual':
            subprocess.run(['patch','--quiet','-p0','-i',HERE/'validator.patch'],cwd=stage,check=True)
        for n,r in graph.items():
            if n not in norm['modules']:
                continue
            rel = utils['source_path'](n)
            for ext,h in {'.lean':r['sourceSHA'], **r['facets']}.items():
                f = (donor/rel).with_suffix(ext)
                assert utils['sha'](f)==h
                utils['copy'](f,(stage/rel).with_suffix(ext))
        if args.source_only:
            for n,r in graph.items():
                assert utils['sha'](stage/utils['source_path'](n))==r['sourceSHA']
            print(f'{args.view}: reconstructed {len(graph)} source files')
            return
        utils['build'](stage,sdk,graph,norm['modules'],work)
        utils['invoke'](stage,sdk,sdk/'leanchecker',*roots[args.view])
        if args.inputs:
            prior['cases'](work,stage,sdk,args.view,args.inputs.resolve())
        if args.typed_controls:
            assert args.view=='actual'
            historical(work,stage,sdk)
        print(f'{args.view}: {len(graph)} source/facet-verified modules and {len(roots[args.view])} kernel roots')

if __name__=='__main__':
    main()
