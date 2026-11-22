"""Elaborate the winner law on the native-bound 3785, 78a or 599 library and exercise an original."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
parent = runpy.run_path(str(here.parent / 'replay.py'))
repo = parent['repo']
revisions = {'3785':'3785b44c44e0c120ba7bfdfa451eff0ca2d25cad',
             '78a':'78a56f80301d39715282834baaebac57cf3c99fb',
             '599':'599b3eb9f277862141b622ebf01ae853291d749c'}

def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def product(n): return n.startswith(('Cli.','Patchelf.'))

def research(up,lo,root,revision,graph):
    parent['materialize'](up,lo,root/'historical',graph,True)
    if revision in ('78a','599'):
        subprocess.run(['patch','-p0','--quiet','-i',str(here/'78a.patch')],cwd=up,check=True)
    aliases={'QualifiedData':'SourceData','QualifiedMover':'DataMove','FinalEarlier':'DataEarlier',
             'FinalRoute':'DataRoute','Normal':'DataNormal'}
    for name,old in aliases.items(): shutil.copyfile(up/(old+'.lean'),up/(name+'.lean'))
    subprocess.run(['patch','-p0','--quiet','-i',str(here/'qualifiers.patch')],cwd=up,check=True)
    for f in here.glob('*.lean'):shutil.copyfile(f,up/f.name)

def verify(args, record=here, source_recipe=research, controls=None):
    pin=revisions[args.revision]
    receipt=json.loads((record/'results.json').read_text())
    g=json.loads(gzip.decompress((record/(args.revision+'-bindings.json.gz')).read_bytes()))
    ledger=repo/receipt[args.revision]['nativeLedger']
    assert digest(ledger)==receipt[args.revision]['nativeLedgerSHA']
    normal=json.loads(gzip.decompress(ledger.read_bytes()))
    assert normal['source']==pin
    sdk=args.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix='elf-winner-') as raw:
        root=Path(raw);lo=root/'lib';up=root/'proof';lo.mkdir();up.mkdir()
        env=os.environ|dict(LEAN_PATH=f'{up}:{lo}',PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def run(*cmd,cwd=up): return subprocess.check_output(cmd,cwd=cwd,env=env,text=True)
        assert 'version 4.29.1' in run(sdk/'lean','--version')
        (root/'version').write_bytes(parent['base']['old']['git'](repo,pin,'version'))
        for name,item in g.items():
            if not product(name):continue
            rel=Path(*name.split('.')).with_suffix('.lean');f=lo/rel;f.parent.mkdir(parents=True,exist_ok=True)
            if name.startswith('Cli.'):
                f.write_bytes((args.product/rel).read_bytes())
            else:
                f.write_bytes(parent['base']['old']['git'](repo,pin,Path('lean')/rel))
            assert digest(f)==item['sourceSHA'],name
            if name in normal['modules']:
                native=normal['modules'][name]
                assert (native['sourceSHA'],native['facets'])==(item['sourceSHA'],item['facets']),name
            for ext,h in item['facets'].items():
                donor=args.product/rel.with_suffix(ext)
                if donor.exists():
                    assert digest(donor)==h,(name,ext)
                    f.with_suffix(ext).symlink_to(donor.resolve())
        source_recipe(up,lo,root,args.revision,g)
        done=set()
        def compile_one(n):
            if n in done:return
            rec=g[n]
            for k in rec['direct']:compile_one(k)
            own=lo if product(n) else up;rel=Path(*n.split('.')).with_suffix('.lean');f=own/rel
            assert digest(f)==rec['sourceSHA'],n
            actual=[]
            for s in run(sdk/'lean','--deps',rel,cwd=own).splitlines():
                dep=Path(s)
                if dep.is_relative_to(sdk.parent):continue
                folder=lo if dep.is_relative_to(lo) else up
                actual.append('.'.join(dep.relative_to(folder).with_suffix('').parts));assert dep.is_file()
            assert actual==rec['direct'],(n,actual)
            if not f.with_suffix('.olean').is_file():run(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel,cwd=own)
            for ext,h in rec['facets'].items():assert digest(f.with_suffix(ext))==h,(n,ext)
            done.add(n)
        for n in g:compile_one(n)
        for n in receipt['kernels']:run(sdk/'leanchecker',n)
        assert run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()==receipt[args.revision]['audit']
        if controls is not None:
            controls(args,root,up,sdk,run)
        elif args.case:
            inp=root/'input';out=root/'out'
            old=json.loads((here.parent/'results.json').read_text())
            src=args.original.resolve(); assert digest(src)==old['installed']
            geom=runpy.run_path(str(parent['publication']/'replay.py'))
            inp.write_bytes(geom['with_os'](geom['zero_comment'](src.read_bytes()),int(args.case),1))
            row=receipt['cases'][args.case];assert digest(inp)==row['source']
            if 'declined' in row:
                refused=subprocess.run([sdk/'lean','--run','WinnerCase.lean',inp,out],cwd=up,env=env,text=True,capture_output=True)
                assert refused.returncode!=0 and (refused.stdout+refused.stderr).strip()==row['declined'] and not out.exists()
                print(args.revision,args.case,row['declined'])
                return
            assert run(sdk/'lean','--run','WinnerCase.lean',inp,out).strip()==row['message']
            assert digest(out)==row['out']
            if args.case=='40':
                modified,offset=runpy.run_path(str(here/'relocation.py'))['alter'](out.read_bytes())
                probe=root/'addend';probe.write_bytes(modified)
                assert (digest(probe),offset)==(row['mutation']['hash'],row['mutation']['offset'])
                assert run(sdk/'lean','--run','RelocationControl.lean',inp,probe).strip().splitlines()==row['mutation']['observations']
        print(args.revision,len(g),'modules checked')
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sdk',type=Path);cli.add_argument('--product',type=Path,required=True,help='flattened source and compiled facets')
    cli.add_argument('--revision',choices=revisions,default='599');cli.add_argument('--case',choices=['40','43','96'])
    cli.add_argument('--original',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7')
    verify(cli.parse_args())
