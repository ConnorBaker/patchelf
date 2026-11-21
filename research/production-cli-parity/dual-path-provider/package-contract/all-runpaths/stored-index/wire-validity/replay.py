"""Rebuild the exact 027b validator cone and f04c action, check the kernel, and execute each small package."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
parent = here.parent.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(parent/'wire-validity'))
from ledger import ledger
args = argparse.ArgumentParser()
args.add_argument('--repo', type=Path, required=True)
args.add_argument('--sdk', type=Path, required=True)
args.add_argument('--lower', type=Path)
a = args.parse_args()
repo, sdk = a.repo.resolve(), a.sdk.resolve()
base = 'research/production-cli-parity/dual-path-provider'
package = base+'/package-contract/all-runpaths'
expected = json.loads((here/'final.json').read_text())
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
def blob(pin, path):
    return sp.check_output(['git','-C',repo,'show',pin+':'+path])

with tempfile.TemporaryDirectory(prefix='typed-stored-') as scratch:
    root = Path(scratch)
    work = root/'proof'; work.mkdir()
    lower = a.lower.resolve() if a.lower else root/'product'
    lower.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f'{work}:{lower}',PATH=f'{sdk}:'+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
    def run(cmd,cwd=work,**kw):
        return sp.run(cmd,cwd=cwd,env=env,check=True,**kw)
    done = set()
    def build(name):
        if name in done:return
        record=expected[name]
        for n in record['deps']:build(n)
        prod=name.startswith('Patchelf.')
        folder=lower if prod else work
        path=Path(*name.split('.')).with_suffix('.lean'); src=folder/path
        if prod and not a.lower:
            src.parent.mkdir(parents=True,exist_ok=True)
            src.write_bytes(blob('027bebb85','lean/'+str(path)))
        assert digest(src)==record['source'],name
        if not prod or not a.lower:
            options=[[]]
            if prod:
                (folder/'setup.json').write_text(json.dumps(dict(name=name,package='patchelf',isModule=True,
                    importArts={},dynlibs=[],plugins=[],options={})))
                options.insert(0,['--setup','setup.json'])
            for opts in options:
                run([sdk/'lean','-DwarningAsError=true',*opts,'-o',path.with_suffix('.olean'),path],folder)
                if digest(src.with_suffix('.olean'))==record['olean']:break
        assert digest(src.with_suffix('.olean'))==record['olean'],name
        done.add(name)
    def source(n,b): (work/(n+'.lean')).write_bytes(b)
    for n in ('Selected','Runtime','Qualify','Election','Decode','SourceAction','Package'):
        earlier=n in ('Selected','Runtime','Qualify')
        sub=base+'/normalize/selector' if n=='Selected' else base+'/package-contract/retag' if earlier else package
        source(n,blob('2be342edb' if earlier else '83a98b768',f'{sub}/{n}.lean'))
    run(['patch','-s','-p1'],input=blob('c417e2003',package+'/independent-readers/two-indices.patch'))
    for n in ('RowEdit','Stored','Apply'):
        source(n,blob('f04c68c2f',f'{package}/stored-index/{n}.lean'))
    with (work/'Stored.lean').open('ab') as f:f.write((here/'emission.lean.inc').read_bytes())
    for n in ('Local','MultiValid','SectionRights'):
        source(n,blob('11e67eaf3',f'{package}/wire-validity/{n}.lean'))
    for n in ('FiniteTyped','WireValidation'):
        source(n,blob('1ca39d78f',f'research/lean-api-audits/ordered-edit-observation/retag/empty-support/{n}.lean'))
    prep=work/'prepare.py'
    prep.write_bytes(blob('11e67eaf3',package+'/wire-validity/prepare.py'))
    run([sys.executable,prep,repo]);run(['patch','-s','-p1','-i',here/'typed.patch'])
    source('Bound',blob('5941054c4e4c18817ea93b120006f835e2c8600b',package+'/stored-index/bounded-choice/Bound.lean'))
    for f in here.glob('*.lean'):shutil.copyfile(f,work/f.name)
    build('Certified')
    run([sdk/'leanchecker','Certified']);assert ledger(work,lower,sdk)==expected
    inputs=root/'dsos';inputs.mkdir()
    fixture=parent/'independent-readers'
    sys.path.insert(0,str(fixture))
    from fixture import generate
    generate(inputs)
    run([sys.executable,here/'fixtures.py',fixture,inputs])
    run([sys.executable,here/'cases.py',sdk,work,lower,inputs,fixture])
    assert json.loads((inputs/'cases.json').read_text())==json.loads((here/'cases.json').read_text())
    result=run([sys.executable,here/'qualify.py',sdk,work,lower,inputs],capture_output=True)
    assert json.loads(result.stdout)==json.loads((here/'require.json').read_text())
print('PASS 52 bindings, kernel, five actual constructed files, both validators and ten DSO loads')
