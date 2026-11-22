"""Replay the forced pool comparison using a flat verified 286 native prefix."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
before=runpy.run_path(str(HERE.parent/'replay.py'))
generic=before['generic']
read=before['read']
sha=generic['sha']
base='3e473afcfd361dc43eea17ae489b2db0a63924bc'
normalSHA='71d81e6c57f965c3ac8395fcbad08b3e56aae79dcd7b65b6e3f668e25f79e85e'

def source_files(work,stage,graph,normal,donor):
    previous=before['at'](base,'lean/Patchelf/CLI/Flags.lean').decode()
    old=(HERE/'Former.lean').read_text()
    for start,stop in [('def moveOrdinaryPoolUsing','def moveOrdinaryPool ('),('def placedPathPool','/-- Each existing move')]:
        body=previous[previous.index(start):previous.index(stop)].strip()
        assert body in old,start
    for name,record in graph.items():
        rel=generic['source_path'](name)
        dest=stage/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if name in normal['modules']:
            for ext,h in {'.lean':record['sourceSHA'],**record['facets']}.items():
                source=(donor/rel).with_suffix(ext)
                assert sha(source)==h,(name,ext)
                generic['copy'](source,dest.with_suffix(ext))
        elif name in ('Former','Forced'):
            dest.write_bytes((HERE/rel).read_bytes())
        elif name=='PublicValidation':
            dest.write_bytes((HERE.parent/rel).read_bytes())
        elif name=='BeforeValidation':
            raw=before['at']('599b3eb9f277862141b622ebf01ae853291d749c','lean/Patchelf/Elf/Validate.lean').decode()
            body=raw[raw.index('def validateElfFileWithSupport'):raw.index('/-- Decidable loadability predicate')]
            dest.write_text('import Patchelf.Elf.Validate\nnamespace Patchelf.Elf.BeforeValidation\n'+body+'end Patchelf.Elf.BeforeValidation\n')
        else:raise ValueError(name)
        assert sha(dest)==record['sourceSHA'],name
    (work/'version').write_bytes(before['at'](base,'version'))

def cases(work):
    with tarfile.open(HERE/'originals.tar.gz') as arc:
        assert set(arc.getnames())=={'base','alias','nix','named-dead','named-live'}
        for name in arc.getnames():
            member=arc.getmember(name)
            assert member.isfile()
            (work/name).write_bytes(arc.extractfile(member).read())
    for name in ['base','named-dead','named-live']:
        raw=(work/name).read_bytes()
        for tag in [15,29]:
            data=bytearray(raw)
            assert data[552:568]==bytes(16)
            struct.pack_into('<QQ',data,552,tag,29)
            (work/f'{name}-dupe{tag}').write_bytes(data)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path,help='pinned SDK bin directory')
    ap.add_argument('product',type=Path,help='flat normal product source+facet directory')
    ap.add_argument('ledger',type=Path,help='product-286e0e4b1/main.json.gz')
    args=ap.parse_args();sdk=args.sdk.resolve();donor=args.product.resolve()
    assert sha(args.ledger)==normalSHA
    normal=read(args.ledger);assert sha(sdk/'lean')==normal['sdk']['lean']
    graph=read(HERE/'286-bindings.json.gz')
    with tempfile.TemporaryDirectory(prefix='patchelf-forced-pool-') as tmp:
        work=Path(tmp);stage=work/'actual';stage.mkdir()
        source_files(work,stage,graph,normal,donor)
        generic['build'](stage,sdk,graph,normal['modules'],work)
        run=lambda *args:generic['invoke'](stage,sdk,*args)
        run(sdk/'leanchecker','Forced','PublicValidation')
        cases(work)
        for script,files,out in [
            ('Last',['named-dead','named-dead-dupe15','named-dead-dupe29'],'last286.log'),
            ('Compare',['base','named-dead','named-live','alias','nix','base-dupe15','named-dead-dupe15','named-dead-dupe29','named-live-dupe15'],'cases286.log'),
            ('Named',['named-dead-dupe29','destination'],'named286.log')]:
            observed=run(sdk/'lean',*generic['FLAGS'],'--run',HERE/(script+'.lean'),*[work/f for f in files])
            assert observed==(HERE/out).read_text(),script
        assert not (work/'destination').exists()
        print('Verified old and factored source, 149 modules, two kernel roots, 27 setter and 6 checker comparisons, and the actual named-cache publication outcome.')
if __name__=='__main__':main()
