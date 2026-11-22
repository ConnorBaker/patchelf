"""Reconstruct both FORCE scopes and the canonical unforced command on their shared native donor."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from materialize import HERE, CUTS, PREPARED, WINNER, materialize, read, sha

SDK_GRAPH = HERE.parent / 'normal-native-d11194a45/main.json.gz'
sys.path.insert(0, str(PREPARED))
from bind import collect

def authenticate(donor, lower, product):
    for n, m in lower.items():
        path = Path(*n.split('.')).with_suffix('.lean')
        dst = product / path
        dst.parent.mkdir(parents=True, exist_ok=True)
        for ext, digest in {'.lean':m['sourceSHA'], **m['facets']}.items():
            src = (donor / path).with_suffix(ext)
            assert sha(src) == digest, (n, ext)
            if src.stat().st_dev == product.stat().st_dev:
                os.link(src.resolve(), dst.with_suffix(ext))
            else:
                shutil.copyfile(src, dst.with_suffix(ext))
        for child, names in m['compilerBindings'].items():
            ref = lower[child]['facets']
            for k, v in names.items():
                assert any(k.endswith(ext) and v==h for ext,h in ref.items()), (n,child,k)

def check(work, sdk, donor, controls):
    shipped=read(SDK_GRAPH)
    assert sha(SDK_GRAPH)=='0307a3266ef9e94ac516ce69ab67bb6525721728634605e07ed44b860d3078e8'
    assert sha(sdk/'lean')==shipped['sdk']['lean']
    native=work/'native'
    native.mkdir()
    normal=shipped['modules']
    authenticate(donor,normal,native)
    materialize(work,native,normal)
    manifests=read(HERE/'bindings.json.gz')
    # Cache by complete ancestor binding. Identical source under a different parent is a different module.
    checked={}
    for view in ('actual','covered','unforced'):
        stage=work/view
        manifest=manifests[view]
        graph=manifest['modules']
        seen={}
        env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f'{stage}:{native}'}
        def build(n):
            if n in seen:return seen[n]
            m=graph[n]
            deps=[build(k) for k in m['direct']]
            key=hashlib.sha256(json.dumps([n,m['source'],m['facets'],sorted(deps)],sort_keys=True).encode()).hexdigest()
            if n not in normal:
                home=native if n.startswith('Patchelf.') else stage
                f=Path(*n.split('.')).with_suffix('.lean')
                src=home/f
                assert sha(src)==m['source'],(view,n)
                if key in checked:
                    for ext in m['facets']:
                        target=src.with_suffix(ext)
                        if not target.exists():
                            os.link(checked[key].with_suffix(ext),target)
                else:
                    subprocess.run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],env=env,cwd=home,check=True)
                    checked[key]=src
                assert all(sha(src.with_suffix(ext))==h for ext,h in m['facets'].items()),(view,n)
            seen[n]=key
            return key
        for root in manifest['roots']:build(root)
        assert collect(list(manifest['roots']),[stage,native],sdk,SDK_GRAPH)==manifest,view
        for root in ({'actual':['ChoiceValidity','ClassPublic','NoClassEffect','PublicValidation','SeparateValidity'],
                      'covered':['ChoiceValidity','OriginalCover','CoverCase'],'unforced':['PublicMain','Prepared','Registered']}[view]):
            subprocess.run([sdk/'leanchecker',root],env=env,cwd=stage,check=True)
    for view in ('actual','covered'):
        home=work/('joint-'+view);home.mkdir()
        source=HERE/('join-'+view+'.lean')
        shutil.copyfile(source,home/'Combined.lean')
        scopes=[home,work/view,work/'unforced',native]
        env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':':'.join(map(str,scopes))}
        for cmd in [[sdk/'lean','-DwarningAsError=true','-o','Combined.olean','Combined.lean'],[sdk/'leanchecker','Combined']]:
            subprocess.run(cmd,env=env,cwd=home,check=True)
        assert collect(['Combined'],scopes,sdk,SDK_GRAPH)==manifests['joint-'+view]
        (home/'Audit.lean').write_text((work/'unforced/AuditTemplate').read_text().replace('import WinnerCase','import Combined'))
        subprocess.run([sdk/'lean','-DwarningAsError=true','Audit.lean'],cwd=home,env=env,check=True)
    if controls:
        runpy.run_path(str(HERE/'cases.py'))['cases'](work,sdk)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('sdk',type=Path);p.add_argument('donor',type=Path)
    p.add_argument('--cases',action='store_true',help='also run frozen GNU-ld and installed libzstd file controls')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='declared-default-') as temp:
        check(Path(temp),args.sdk.resolve(),args.donor.resolve(),args.cases)
