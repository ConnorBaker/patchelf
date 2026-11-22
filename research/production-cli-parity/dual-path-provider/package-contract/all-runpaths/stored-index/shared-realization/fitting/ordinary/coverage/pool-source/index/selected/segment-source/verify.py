"""Replay both source treatments on the pinned native product without relinking it."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
selected = here.parent
baseline = selected / 'adaptive-source'
prior = runpy.run_path(str(baseline / 'replay.py'))
measure = runpy.run_path(str(here / 'measure.py'))['measure']
segment_cases = runpy.run_path(str(here / 'cases.py'))['segment_cases']
pin = '4905727c38dc628f9fc428525c7a8817e1c5111a'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def data(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def rel(n):
    return Path(*n.split('.')).with_suffix('.lean')

def pinned_recipe():
    for name in ['replay.py', 'policy.patch', 'bindings.json.gz']:
        f = baseline / name
        expected = sp.check_output(['git', 'show', f'{pin}:{f.relative_to(prior["repo"])}'], cwd=prior['repo'])
        assert f.read_bytes() == expected, name

def cmd(sdk, root, product, *args):
    env = os.environ | {'PATH': str(sdk) + ':' + os.environ['PATH'], 'LEAN_PATH': f'{root}:{product}'}
    return sp.check_output(args, env=env, cwd=root, text=True)

def verify_fields(root, rec, name):
    path = root / rel(name)
    assert sha(path) == rec['sourceSHA'], name
    for ext, digest in rec['facets'].items():
        assert sha(path.with_suffix(ext)) == digest, (name,ext)

def run(args):
    pinned_recipe()
    sdk, product = args.sdk.resolve(), args.product.resolve()
    assert 'version 4.29.1, aarch64-unknown-linux-gnu, commit f72c35b3f637c8c6571d353742168ab66cc22c00' in sp.check_output([sdk/'lean','--version'], text=True)
    base = data(baseline/'bindings.json.gz')
    manifests = {k:data(here/(k+'-graph.json.gz')) for k in ['source','optional']}
    with tempfile.TemporaryDirectory(prefix='segment-law-') as t:
        area = Path(t)
        for name, rec in base.items():
            if name.startswith(('Patchelf.','Cli.')): verify_fields(product, rec, name)
        for mode, manifest in manifests.items():
            u = area/mode
            u.mkdir()
            if args.base:
                for name, rec in base.items():
                    if name.startswith(('Patchelf.','Cli.')) or name not in manifest: continue
                    f = args.base.resolve()/rel(name)
                    assert sha(f) == rec['sourceSHA']
                    shutil.copyfile(f,u/f.name)
                    for ext, digest in rec['facets'].items():
                        if not f.with_suffix(ext).exists(): continue
                        assert sha(f.with_suffix(ext)) == digest
                        shutil.copyfile(f.with_suffix(ext),(u/f.name).with_suffix(ext))
            else: prior['sources'](u,product,area/(mode+'-earlier'))
            if mode == 'optional':
                for n in ['SegmentLaws','OptionalSegments']: shutil.copyfile(here/rel(n),u/rel(n))
            else:
                shutil.copyfile(here/'SegmentLaws.lean',u/'SegmentGeometry.lean')
                sp.run(['patch','--quiet','-p1','-i',here/'comparator.patch'],cwd=u,check=True)
                for n in ['Controls','OriginalSegments']: shutil.copyfile(here/rel(n),u/rel(n))
            changed = {n for n in manifest if n not in base or manifest[n]['sourceSHA'] != base[n]['sourceSHA']}
            built = set()
            def build(n):
                if n in built: return
                rec = manifest[n]
                for k in rec['direct']: build(k)
                if any(k in changed for k in rec['direct']): changed.add(n)
                if not n.startswith(('Patchelf.','Cli.')):
                    f = u/rel(n)
                    assert sha(f) == rec['sourceSHA'], n
                    if n in changed or not args.base or not f.with_suffix('.olean').exists():
                        cmd(sdk,u,product,sdk/'lean','-DwarningAsError=true','-o',rel(n).with_suffix('.olean'),rel(n))
                    verify_fields(u, rec, n)
                built.add(n)
            roots = (['BothPolicies','SegmentLaws','OptionalSegments'] if mode == 'optional'
                     else ['CleanValidity','SuccessfulMove','BothPolicies','BothCases','Controls','OriginalSegments'])
            for n in roots:build(n)
            g,c = measure(sdk,u,product,prior['native']['modules'],roots)
            assert g==manifest and c==json.loads((here/'results.json').read_text())['cost'][mode]
            top = 'OptionalSegments' if mode=='optional' else 'BothPolicies'
            cmd(sdk,u,product,sdk/'leanchecker',top)
            print(mode, c[top])
            if not args.zstd or mode == 'optional': continue
            z = args.zstd.resolve()
            cases = prior['cases'](z) | dict(segment_cases(z.read_bytes())) | {'zstd':z.read_bytes()}
            results = json.loads((here/'results.json').read_text())
            for key, fixture in cases.items(): (area/key).write_bytes(fixture)
            for name, case in results['files'].items():
                f, out = area/name, area/'emitted'
                text = cmd(sdk,u,product,sdk/'lean','--run','BothCases.lean',f,out)
                assert sha(f)==case['original'] and sha(out)==case['output'] and text.strip()==case['result']
            for a,b,m in [('interp-aliased','interp-together','interp'),('zstd','load-add-alignment','load'),('zstd','unread-paddr','other')]:
                s=cmd(sdk,u,product,sdk/'lean','--run','Controls.lean',area/a,area/b,m).strip()
                assert s in results['paired_updates']

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['sdk','product','base','zstd']:
        p.add_argument('--'+arg,type=Path,required=arg in ['sdk','product'])
    run(p.parse_args())
