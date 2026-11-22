"""Check the complete original-source proof at the candidate CLI and replay a package case."""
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

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
publication = here.parents[1]
selected = publication.parent
base = runpy.run_path(str(selected / 'adaptive-source/replay.py'))
repo = base['repo']

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def materialize(up, lo, earlier, graph, data=False):
    base['sources'](up, lo, earlier)
    historical = runpy.run_path(str(publication / 'check.py'))
    ordinary = historical['ORDINARY'] / 'publication'
    (up/'OSPathFrame.lean').write_bytes(base['old']['git'](repo, '3da3fe8c8', historical['HISTORICAL']))
    for name in ['OrderedPayload', 'MovingPayload', 'CapacityMiss']:
        shutil.copyfile(publication/(name+'.lean'), up/(name+'.lean'))
    shutil.copyfile(ordinary/'PublicationProjection.lean', up/'PublicationProjection.lean')
    shutil.copyfile(here.parent/'Chosen.lean', up/'Chosen.lean')
    for name, original in [('ClassMiss', publication/'ClassMiss.lean'),
                           ('PreparedRoles', ordinary/'OrdinaryPublication.lean'),
                           ('SourcePreparation', publication/'MovedPublish.lean')]:
        dest = up/(name+'.lean')
        shutil.copyfile(original, dest)
        subprocess.run(['patch', '--quiet', dest, here/(name+'.patch')], check=True)
    for src in here.glob('*.lean'):
        shutil.copyfile(src, up/src.name)
    if data:
        pairs = {'DataRoles':'PreparedRoles', 'SourceData':'SourcePreparation', 'DataMove':'PreparedMove',
                 'DataClass':'RouteClass','DataMiss':'ClassMiss','DataEarlier':'ObserveStages',
                 'DataRoute':'RoutePrepared','DataNormal':'NormalForce','DataDenied':'TwoCandidates',
                 'DataPayload':'RejectPayload','DataVisible':'VisibleForce','DataCase':'NormalCase'}
        for name, template in pairs.items():
            dest = up/(name+'.lean')
            shutil.copyfile(up/(template+'.lean'), dest)
        subprocess.run(['patch','--quiet','-p0','-i',str(here/'data/transport.patch')],cwd=up,check=True)
        for src in (here/'data').glob('*.lean'):
            shutil.copyfile(src,up/src.name)


def verify(args):
    sdk = args.sdk.resolve()
    record = here/'data' if args.data else here
    g = json.loads(gzip.decompress((record/'bindings.json.gz').read_bytes()))
    receipt = json.loads((record/'results.json').read_text())
    pin = receipt['product']
    ledger=here.parent/('native-'+pin[:9])/'main.json.gz'
    assert sha(ledger)==receipt['normalLedgerSHA']
    normal=json.loads(gzip.decompress(ledger.read_bytes()))
    assert normal['source']==pin
    for name in g.keys() & normal['modules'].keys():
        rec=normal['modules'][name]
        assert (rec['sourceSHA'],rec['facets'])==(g[name]['sourceSHA'],g[name]['facets']), name
    with tempfile.TemporaryDirectory(prefix='prepare-from-original-') as tmp:
        root = Path(tmp); lo, up = root/'lib', root/'proof'
        lo.mkdir(); up.mkdir()
        env = os.environ|dict(LEAN_PATH=os.pathsep.join(map(str,(up,lo))),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def run(*cmd, cwd=up):
            return subprocess.check_output(cmd, cwd=cwd, env=env, text=True)
        assert 'version 4.29.1' in run(sdk/'lean','--version')
        def product(n): return n.startswith(('Patchelf.','Cli.'))
        (root/'version').write_bytes(base['old']['git'](repo,pin,'version'))
        built = set()
        for name, rec in g.items():
            if not product(name): continue
            rel = Path(*name.split('.')).with_suffix('.lean'); f=lo/rel
            f.parent.mkdir(exist_ok=True,parents=True)
            if name.startswith('Cli.'):
                if args.product and (args.product/rel).is_file():
                    f.write_bytes((args.product/rel).read_bytes())
                else:
                    f.write_bytes(base['old']['git'](args.cli or repo/'lean/.lake/packages/Cli',base['old']['cli'],rel))
            else: f.write_bytes(base['old']['git'](repo,pin,Path('lean')/rel))
            assert sha(f)==rec['sourceSHA'], name
            if args.product and (args.product/rel.with_suffix('.olean')).is_file():
                for ext,digest in rec['facets'].items():
                    source=args.product/rel.with_suffix(ext); assert sha(source)==digest,(name,ext)
                    f.with_suffix(ext).symlink_to(source.resolve())
                built.add(name)
        materialize(up,lo,root/'historical',g,args.data)
        done=set()
        def check(n):
            if n in done:return
            rec=g[n]
            for dep in rec['direct']: check(dep)
            loc=lo if product(n) else up; rel=Path(*n.split('.')).with_suffix('.lean')
            assert sha(loc/rel)==rec['sourceSHA'], n
            deps=[]
            for line in run(sdk/'lean','--deps',rel,cwd=loc).splitlines():
                f=Path(line)
                if f.is_relative_to(sdk.parent): continue
                owner=lo if f.is_relative_to(lo) else up
                deps.append('.'.join(f.relative_to(owner).with_suffix('').parts))
                assert f.is_file(),f
            assert sorted(deps)==sorted(rec['direct']),(n,deps)
            if n not in built: run(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel,cwd=loc)
            for ext,digest in rec['facets'].items():
                f=(loc/rel).with_suffix(ext)
                assert sha(f)==digest,(n,ext,sha(f),digest)
            done.add(n)
        for n in g:check(n)
        for n in receipt['kernelRoots']:run(sdk/'leanchecker',n)
        shutil.copyfile(record/'Audit.lean',up/'Audit.lean')
        report=run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()
        assert report==receipt['audit'],report
        audit=(record/'Audit.lean').read_text()
        for name,expected in receipt.get('driverAudits',{}).items():
            template=audit[audit.index('open Lean'):]
            guard=next(line for line in template.splitlines() if line.lstrip().startswith('if env.header'))
            template=template.replace(guard,f'    if env.header.moduleNames[idx.toNat]! == `{name} then')
            (up/'DriverAudit.lean').write_text(f'import Lean\nimport {name}\n'+template)
            actual=run(sdk/'lean','-DwarningAsError=true','DriverAudit.lean').strip()
            assert actual==expected,(name,actual)
        if args.case is None:return
        src=args.original.resolve(); assert sha(src)==receipt['installed']
        geometry=runpy.run_path(str(publication/'replay.py'))
        case=receipt['cases'][args.case]; inp=root/'input'; out=root/'output'
        inp.write_bytes(geometry['with_os'](geometry['zero_comment'](src.read_bytes()),int(args.case),1))
        assert sha(inp)==case['source']
        message=run(sdk/'lean','-DwarningAsError=true','--run',case['driver']+'.lean',inp,out).strip()
        assert message==case['message'],message
        assert (sha(out) if out.exists() else None)==case['output']
        if 'earlier' in case:
            text=run(sdk/'lean','-DwarningAsError=true','--run','StageCase.lean',inp,root/'early')
            assert text.strip().splitlines()==case['earlier']
            for arm in ['preferred','typed']:
                assert sha(root/('early.'+arm))==case['earlierSHA']
        if 'routed' in case:
            route_out=root/'normal'
            msg=run(sdk/'lean','-DwarningAsError=true','--run',receipt['normalCase']+'.lean',inp,route_out).strip()
            assert msg==case['routed'] and sha(route_out)==case['measuredNormalOutput'],(msg,sha(route_out))
        print(args.case,message,case['output'])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sdk',type=Path)
    cli.add_argument('--product',type=Path,help='verified flattened product facets on this revision')
    cli.add_argument('--cli',type=Path,help='pinned Cli Git checkout for a cold graph')
    cli.add_argument('--data',action='store_true',help='use 3785 actual byte and warning-subject preparation')
    cli.add_argument('--original',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libzstd.so.1.5.7')
    cli.add_argument('--case',choices=['40','43','96'])
    verify(cli.parse_args())
