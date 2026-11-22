"""Recompute the case-77 singleton restoration and its ownership controls on the 3e release source."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent

R=next(p for p in HERE.parents if (p/'research/current-plan.json').is_file())
NATIVE=next((R/'research').rglob('product-3e473afcf/main.json.gz'))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(sdk,lower,record=False):
    native=json.loads(gzip.decompress(NATIVE.read_bytes()))
    assert digest(NATIVE)=='68677b524135348b0e3a00c718a696b3d01d2f7c39b436746981a7cf9a6454cb'
    assert native['source']=='ee383e1dd4b74455efc7a8c8c8b52cec8aecf31a'
    with tempfile.TemporaryDirectory(prefix='patchelf-select-tail-') as tmp:
        work=Path(tmp);env=os.environ|dict(LEAN_PATH=f'{work}:{lower}',PATH=f"{sdk}:{os.environ['PATH']}")
        def cmd(*args):return subprocess.check_output(args,env=env,cwd=work,stderr=subprocess.STDOUT,text=True).strip()
        parents={}
        def visit(n):
            if n in parents:return
            entry=native['modules'][n];root=Path(*n.split('.'))
            src=(lower/root).with_suffix('.lean')
            if not src.is_file():
                src=work/root.with_suffix('.lean');src.parent.mkdir(parents=True,exist_ok=True)
                src.write_bytes(subprocess.check_output(['git','show',f'3e473afcf:lean/{root}.lean'],cwd=R))
            assert digest(src)==entry['sourceSHA']
            for e,h in entry['facets'].items():assert digest((lower/root).with_suffix(e))==h,(n,e)
            deps=[]
            for x in cmd(sdk/'lean','--deps',src).splitlines():
                p=Path(x)
                if p.is_relative_to(sdk.parent):continue
                deps.append('.'.join(p.relative_to(lower).with_suffix('').parts))
            assert sorted(set(deps))==sorted(set(entry['direct']))
            parents[n]=dict(physical=entry['physical'],sourceSHA=entry['sourceSHA'],facets=entry['facets'],direct=deps)
            for k in deps:visit(k)
        visit('Patchelf.Elf.FileTrailer')
        upper={}
        for name in ('CaseRestore','CaseVacant','ObserveRestore'):
            f=work/(name+'.lean');shutil.copyfile(HERE/f.name,f)
            cmd(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',f.with_suffix('.olean').name,f.name)
            cmd(sdk/'leanchecker',name)
            upper[name]=dict(sourceSHA=digest(f),olean=digest(f.with_suffix('.olean')),physical=len(f.read_text().splitlines()),
                direct=['.'.join(x.relative_to(lower if x.is_relative_to(lower) else work).with_suffix('').parts)
                        for x in map(Path,cmd(sdk/'lean','--deps',f.name).splitlines()) if not x.is_relative_to(sdk.parent)])
        audit=work/'Audit.lean';audit.write_text('''import Lean
import ObserveRestore
open Lean
run_elab do
  let env ← getEnv
  let mut seen := 0
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless [`CaseRestore,`CaseVacant,`ObserveRestore].contains env.header.moduleNames[i.toNat]! do continue
    let axioms ← collectAxioms n
    if ci.isUnsafe || axioms.any (fun c => ![`propext,`Classical.choice,`Quot.sound].contains c) then throwError "unexpected {n}: {axioms}"
    seen := seen+1
  logInfo m!"{seen} checked declarations, standard axioms"
''')
        audited=cmd(sdk/'lean','-DwarningAsError=true',audit.name)
        src=work/'source';src.write_bytes(base64.b64decode(json.loads(gzip.decompress((HERE.parents[2]/'activated/source-contract/originals.json.gz').read_bytes()))['basic']))
        assert digest(src)=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
        b=gzip.decompress((HERE/'encoded.raw.gz').read_bytes());assert hashlib.sha256(b).hexdigest()=='3bebf687966e8a31dbf53e2ee484a5484d707e95b09f467e2c1c87840daded43'
        controls={}
        for label in ('vacant','equal','occupied','owned'):
            val=bytearray(b)
            if label in ('equal','owned'):val[2048]=src.read_bytes()[2048]
            elif label=='occupied':val[2048]=37
            if label=='owned':
                pos=struct.unpack_from('<Q',val,40)[0]+9*64;struct.pack_into('<I',val,pos+4,1);struct.pack_into('<Q',val,pos+24,2048)
            file=work/label;file.write_bytes(val)
            controls[label]=dict(rawSHA=digest(file),outcome=cmd(sdk/'lean','--run','ObserveRestore.lean',src,file,label))
        result=dict(source='3e473afcf',nativeLedgerSHA=digest(NATIVE),sdk=cmd(sdk/'lean','--version'),parents=parents,upper=upper,audit=audited,controls=controls)
        receipt=HERE/'checked.json.gz'
        if record:receipt.write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
        else:assert result==json.loads(gzip.decompress(receipt.read_bytes()))
        print(audited);print('parents',len(parents),sum(r['physical'] for r in parents.values()),sum(len(r['direct']) for r in parents.values()))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('sdk',type=Path);parser.add_argument('normal_lean_lib',type=Path)
    parser.add_argument('--record',action='store_true');a=parser.parse_args();run(a.sdk.resolve(),a.normal_lean_lib.resolve(),a.record)
