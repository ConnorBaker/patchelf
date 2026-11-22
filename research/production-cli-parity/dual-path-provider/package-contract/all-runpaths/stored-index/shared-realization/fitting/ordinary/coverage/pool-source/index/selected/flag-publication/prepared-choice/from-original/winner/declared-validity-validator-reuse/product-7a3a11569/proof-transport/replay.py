"""Re-elaborate or bind the candidate's six affected proof views to its normal native ledger."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
from sources import HERE, WINNER, prepare
from measure import PRODUCT, VARIANTS, source_path, sha
from audit import verify as audit

REV='7a3a11569c1993d8dc89d8575ec89fc439b809b3'
LEDGER='f4628f39809ff37b906f7de2f5e45b867beb5e75eefe9a6090f1be830e59f53f'
CODEPATH={'proof':['proof'],'struct':['struct','proof'],'trailer':['trailer','struct','proof'],
          'stored':['stored','proof'],'inline':['inline','struct','stored','proof'],'lib':[]}
EXT=['.olean','.olean.server','.olean.private','.ir']

def borrow(source,dest):
    try:
        os.link(source.resolve(),dest)
    except OSError:
        shutil.copyfile(source,dest)

def verify(sdk,donor,stage=None,controls=False,installed=None):
    repo=next(d for d in HERE.parents if (d/'research/current-plan.json').is_file())
    lock=HERE.parent/'main.json.gz';assert sha(lock)==LEDGER
    normal=json.loads(gzip.decompress(lock.read_bytes()));assert normal['source']==REV
    manifest=json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
    records=manifest['records'];sources=manifest['sources']
    assert sha(sdk/'lean')==normal['sdk']['lean']
    with tempfile.TemporaryDirectory(prefix='replay-7a-winner-') as scratch:
        t=Path(scratch);lib=t/'lib';lib.mkdir()
        (t/'version').write_bytes(subprocess.check_output(['git','-C',repo,'show',REV+':version']))
        for key,rec in records.items():
            tier,n=key.split('/',1)
            if tier!='lib':continue
            f=source_path(n);target=lib/f;target.parent.mkdir(parents=True,exist_ok=True)
            if n in normal['modules']:
                old=normal['modules'][n]
                assert (old['sourceSHA'],old['facets'])==(rec['sourceSHA'],rec['facets']),n
                for ext,h in {'.lean':rec['sourceSHA'],**rec['facets']}.items():
                    src=(donor/f).with_suffix(ext);assert sha(src)==h,(n,ext)
                    borrow(src,target.with_suffix(ext))
            else:
                target.write_bytes(subprocess.check_output(['git','-C',repo,'show',f'{REV}:lean/{f}']))
                assert sha(target)==rec['sourceSHA'],n
        for n,r in normal['modules'].items():
            for child,facets in r['compilerBindings'].items():
                if 'lib/'+child not in records:continue
                expected=records['lib/'+child]
                for path,h in facets.items():
                    facet=next(e for e in EXT if path.endswith(e))
                    assert expected['facets'][facet]==h,(n,child,path)
        prepare(t)
        done=set();rebuilt=0
        def call(tier,*cmd):
            layers=[t/x for x in CODEPATH[tier]]+[lib]
            env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,layers))}
            return subprocess.check_output(cmd,cwd=t/tier,env=env,text=True,stderr=subprocess.STDOUT)
        def build(mode,n):
            nonlocal rebuilt
            tier=sources[mode][n];key=tier+'/'+n
            if key in done:return
            r=records[key]
            for k in r['direct']:build(mode,k)
            f=source_path(n);home=t/tier;src=home/f;assert sha(src)==r['sourceSHA'],key
            lines=call(tier,sdk/'lean','--deps',f).splitlines();deps=[]
            for line in lines:
                file=Path(line)
                if file.is_relative_to(sdk.parent):continue
                root=next(root for root in [t/k for k in CODEPATH[tier]]+[lib] if file.is_relative_to(root))
                child='.'.join(file.relative_to(root).with_suffix('').parts)
                assert file.is_file() and sha(file)==records[root.name+'/'+child]['facets']['.olean'],(key,child)
                deps.append(child)
            assert deps==r['direct'],(key,deps,r['direct'])
            if not src.with_suffix('.olean').is_file():
                if stage:
                    for ext,h in r['facets'].items():
                        old=(stage/tier/f).with_suffix(ext)
                        assert sha(old)==h
                        borrow(old,src.with_suffix(ext))
                else:
                    call(tier,sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f)
                    rebuilt+=1
            for ext,h in r['facets'].items():assert sha(src.with_suffix(ext))==h,(key,ext)
            done.add(key)
        for mode,(_,roots) in VARIANTS.items():
            for name in roots:build(mode,name)
        assert len(done)==len(records)
        template=(WINNER/'Audit.lean').read_text()
        assert audit(t,sdk,template)==json.loads((HERE/'audit.json').read_text())
        from matched import compare
        assert compare(t,sdk)==json.loads((HERE/'matched.json').read_text())
        if controls:
            from controls import exercise
            exercise(t,call,sdk,installed)
        print(f'{len(done)} bound module versions, {rebuilt} fresh compiles, six proof views, complete audits')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('--product',required=True,type=Path)
    p.add_argument('--verified-stage',type=Path,help='optional retained compiled tiers; source, facets and dependencies are still verified')
    p.add_argument('--controls',action='store_true')
    p.add_argument("--installed",type=Path,help="optionally include the installed-derived 40 and 43 controls")
    a=p.parse_args()
    verify(a.sdk.resolve(),a.product.resolve(),a.verified_stage.resolve() if a.verified_stage else None,a.controls,a.installed)
