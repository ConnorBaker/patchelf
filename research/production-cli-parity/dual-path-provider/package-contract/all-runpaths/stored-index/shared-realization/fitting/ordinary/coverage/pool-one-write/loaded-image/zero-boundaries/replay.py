"""Rebuild the actual patched module, legacy function and proofs from eight pinned Git sources."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
pin = 'b1fdcd3026753cf6f79779607988bca012a5817a'
ledger = json.loads(gzip.decompress((here.parent.parent/'object-support/bindings.json.gz').read_bytes()))
digest = lambda b: hashlib.sha256(b).hexdigest()
original = lambda f: subprocess.check_output(['git','-C',repo,'show',f'{pin}:lean/{f}'])

def replay(sdk, tmp, bench):
    out = tmp/'lean'
    out.mkdir()
    env = os.environ | {'LEAN_PATH':str(out), 'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def cmd(*args):
        res = subprocess.run(args, cwd=out, env=env, text=True, capture_output=True)
        if res.returncode:
            raise RuntimeError(f'{args} failed\n{res.stdout}{res.stderr}')
        return res.stdout
    assert 'version 4.29.1' in cmd(sdk/'lean','--version')
    modules = []
    project = 'Patchelf.Elf.ClassObjects'
    def collect(name):
        if name in modules:
            return
        for dep in ledger[name]['direct']:
            collect(dep)
        rel = Path(*name.split('.')).with_suffix('.lean')
        body = original(rel)
        assert digest(body) == ledger[name]['sourceSHA']
        (out/rel).parent.mkdir(parents=True,exist_ok=True)
        (out/rel).write_bytes(body)
        modules.append(name)
    collect(project)
    assert len(modules)==8
    changed = out/'Patchelf/Elf/ClassObjects.lean'
    before = changed.read_text()
    patch = here/'zero-fill.patch'
    assert digest(patch.read_bytes()) == '69d394ed812f77011a80dac6ef61018ea918341381396f08f7b84c285415ee66'
    subprocess.run(['patch','--batch','--fuzz=0','-s','-p1','-i',patch],cwd=tmp,check=True)
    assert digest(changed.read_bytes()) == '979d478c597327c677cab8ed61c820e13737452cafa7b50477ece7cb67a4c875'
    old = before[before.index('def objectPayload'):before.index('abbrev ObjectValue')]
    (out/'Baseline.lean').write_text('import Patchelf.Elf.ClassObjects\nopen Patchelf.Elf.ClassView\nnamespace Baseline\n'+old+'end Baseline\n')
    split = (here.parent/'SplitBSS.lean').read_bytes()
    assert digest(split) == '1efe1052a00810c82cb25a78540e7417a8a81003d6ad7ec917706ee2adaf244d'
    (out/'SplitBSS.lean').write_text(split.decode().replace('import Patchelf.Elf.ClassObjects','import Baseline').replace('objectPayload','Baseline.objectPayload'))
    for name in ('ZeroCells','ZeroCases','CompareZero'):
        shutil.copy(here/(name+'.lean'),out)
    extra = {'Baseline':[project],'SplitBSS':['Baseline'],'ZeroCells':['Baseline'],
             'ZeroCases':['ZeroCells','SplitBSS'],'CompareZero':['ZeroCases']}
    owned = ('Patchelf.Elf.ClassView.zeroFillCovers','Patchelf.Elf.ClassView.objectPayload',
             'Baseline.objectPayload','ZeroCells.edges','ZeroCells.zero','ZeroCells.uniform_iff','ZeroCells.ext',
             'ZeroCells.offsetZero','ZeroCells.changedOnly','ZeroCells.keepsSuccess',
             'ZeroCases.repairedSplit','ZeroCases.blockedInterior','ZeroCases.mixedLimit','endpointOnly')
    report = {}
    for name in [*modules,*extra]:
        rel=Path(*name.split('.')).with_suffix('.lean')
        dep=cmd(sdk/'lean','--deps',rel).splitlines()
        actual={Path(p).relative_to(out).with_suffix('').as_posix().replace('/','.') for p in dep if Path(p).is_relative_to(out)}
        assert actual==set(extra[name] if name in extra else ledger[name]['direct'])
        report[name] = cmd(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel).splitlines()
        if name == project or name in extra:
            cmd(sdk/'leanchecker',name)
    (out/'Audit.lean').write_text('import CompareZero\n'+''.join(f'#print axioms {n}\n' for n in owned))
    receipts=cmd(sdk/'lean','-DwarningAsError=true','Audit.lean').splitlines()
    assert len(receipts)==len(owned) and all('sorryAx' not in r and all(a in ('propext','Quot.sound','Classical.choice')
        for a in r.partition('[')[2].removesuffix(']').split(', ') if a) for r in receipts)
    result={'product':pin,'patched_source':digest(changed.read_bytes()),'kernel':report,'audit':receipts}
    if bench:
        result['interpreter_ns_per_call']=[cmd(sdk/'lean','--run','CompareZero.lean').splitlines() for _ in range(3)]
    return result

if __name__ == '__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('sdk',type=Path); args.add_argument('--bench',action='store_true')
    opt=args.parse_args()
    with tempfile.TemporaryDirectory() as td:
        print(json.dumps(replay(opt.sdk.resolve(),Path(td),opt.bench),indent=2))
