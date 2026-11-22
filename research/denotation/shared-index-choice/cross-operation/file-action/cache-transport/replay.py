"""Rebuild the enrolled dependency editor and exercise both orders of cache erasure."""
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
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent/'replay.py'))
BATTERIES = '756e3321fd3b02a85ffda19fef789916223e578c'

def sources(work):
    PARENT['sources'](work)
    subprocess.run(['patch','-s','-p1','-i',HERE/'transport.patch'],check=True,cwd=work)

def verify(sdk,work,stage,build=True,batteries=None,controls=True):
    graph=PARENT['bindings'](sdk,work,build)
    parent=json.loads(gzip.decompress((HERE.parent/'bindings.json.gz').read_bytes()))
    delta=json.loads((HERE/'bindings-delta.json').read_text())
    assert parent.keys()==graph.keys() and graph==parent|delta
    assert sorted(delta)==sorted(n for n in graph if parent[n]!=graph[n])
    counts=[len(graph),sum(v['lines'] for v in graph.values()),sum(len(v['imports']) for v in graph.values())]
    assert counts==[147,34902,345]
    assert PARENT['review'](sdk,work,stage)==json.loads((HERE.parent/'result.json').read_text())['cases']

    # The ordinary transform has no Batteries dependency. The comparison proof uses its IO instances.
    if batteries is None:
        batteries=Path.home()/'Packages/mathlib4/.lake/packages/batteries'
    imported=Path('Batteries/Lean/LawfulMonad.lean')
    file=stage/imported
    file.parent.mkdir(parents=True,exist_ok=True)
    file.write_bytes(subprocess.check_output(['git','-C',batteries,'show',BATTERIES+':'+str(imported)]))
    assert hashlib.sha256(file.read_bytes()).hexdigest()=='c569c1801f12a07da280f702e499dcd7cb811cad78cab25171e9710d026ede0b'
    migration=stage/'FlagMigration.lean'
    shutil.copyfile(HERE/migration.name,migration)
    original=subprocess.check_output(['git','-C',HERE,'show',PARENT['PRIOR']['REV']+':lean/Patchelf/CLI/Flags.lean'],text=True)
    a=original.index('  if !a.replacements.isEmpty then',original.index('def flagRunActions '))
    b=original.index('  if !(a.byteStrings "--add-needed")',a)
    assert migration.read_text().partition('FlagRun Unit := do\n')[2].partition('theorem replacement')[0]==original[a:b]
    env=PARENT['env'](sdk,work)
    env['LEAN_PATH']=os.pathsep.join(map(str,[stage,work]))
    def check(args):
        return subprocess.check_output(args,env=env,cwd=stage,text=True)
    for f in (imported,Path(migration.name)):
        check([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f])
    check([sdk/'leanchecker','FlagMigration'])
    assert check([sdk/'lean','-DwarningAsError=true',HERE.parent/'FileAudit.lean']).strip()=='371 declarations'
    if controls:
        actual=check([sys.executable,'-B',HERE/'controls.py',sdk/'lean']).splitlines()
        assert [line.rstrip(' ') for line in actual]==(HERE/'controls.log').read_text().splitlines()
    print(counts)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path)
    ap.add_argument('--product',type=Path,help='verify an already compiled flat candidate')
    ap.add_argument('--batteries',type=Path,help='Git checkout containing the pinned Batteries source')
    args=ap.parse_args()
    with TemporaryDirectory(prefix='patchelf-cache-transport-replay-') as temp:
        stage=Path(temp)
        work=args.product.resolve() if args.product else stage/'product'
        if not args.product:sources(work)
        verify(args.sdk.resolve(),work,stage,not args.product,args.batteries)
