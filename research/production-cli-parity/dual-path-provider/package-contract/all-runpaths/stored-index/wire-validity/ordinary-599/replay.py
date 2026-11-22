"""Check the ordinary 599 command and its alternate-pool boundary on the generated AArch64 DSO."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
STORED = HERE.parents[1]
REPO = next(d for d in HERE.parents if (d/'.git').exists())
WIRES = json.loads((HERE.parent/'cases.json').read_text())
FIX = STORED.parent/'independent-readers'
NORMAL = next(STORED.glob('**/normal-native-599b3eb9/main.json.gz'))
MEASURE = runpy.run_path(str(next(STORED.glob('**/selected/segment-source/measure.py'))))['measure']
def sha(b): return hashlib.sha256(b).hexdigest()

def verify(d, native, sdk, product):
    receipt = json.loads((NORMAL.parent/'receipt.json').read_text())
    assert sha(native.read_bytes()) == receipt['nativeSHA']
    assert sha(NORMAL.read_bytes()) == receipt['mainSHA']
    ledger = json.loads(gzip.decompress(NORMAL.read_bytes()))
    assert ledger['source'] == '599b3eb9f277862141b622ebf01ae853291d749c'
    env = os.environ | dict(LEAN_PATH=f'{d}:{product}',PATH=f"{sdk}:{os.environ['PATH']}")
    def run(*args):
        return sp.check_output(args,cwd=d,env=env,text=True,stderr=sp.STDOUT).strip()
    assert '4.29.1' in run(sdk/'lean','--version')
    roots = ['Patchelf.CLI.Flags','ForceAdmission','Probe']
    for n in roots[1:]:
        shutil.copyfile(HERE/(n+'.lean'),d/(n+'.lean'))
        run(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',n+'.lean')
        assert not run(sdk/'leanchecker',n)
    audit=run(sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean')
    graph, cost = MEASURE(sdk,d,product,ledger['modules'],roots)
    src = (product/'Patchelf/CLI/Flags.lean').read_text()
    assert src.count('&& storedPathValid pathInput out requested')==1
    block = src[src.index('          let accepted := foreign ||'):src.index('          if accepted then')]
    assert '(!opts.forceRpath && (stageInterpreter).isNone && storedPathValid pathInput out requested)' in block
    # Apply the theorem to the exact gate expression extracted from the authenticated
    # production source; Lean must identify both types by definitional equality.
    foreign = next(line.strip() for line in src.splitlines() if line.startswith('  let foreign :='))
    guard = block.split('let accepted := ',1)[1].strip()
    binding = """import ForceAdmission
open Patchelf Elf ClassView CLI
example (h : (movablePath? a opts src).isSome) (stageInterpreter : Option ByteArray)
    (pathInput out requested : ByteArray)
    (ok : (let input := src
           FOREIGN
           GUARD)) : (validateBytes out).isOk :=
  ForceAdmission.classAdmission h stageInterpreter pathInput out requested ok
""".replace('FOREIGN',foreign).replace('GUARD',' '.join(guard.split()))
    (d/'FromSelected.lean').write_text(binding)
    run(sdk/'lean','-DwarningAsError=true',d/'FromSelected.lean')
    fixture = runpy.run_path(str(FIX/'fixture.py'))
    fixture['generate'](d)
    run(sys.executable,'-B',HERE.parent/'fixtures.py',FIX,d)
    headers = fixture['sections']((d/'control').read_bytes())
    _,dh,dyn = headers['.dynamic']
    _,_,sym = headers['.dynsym']
    pos = next(i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',(d/'control').read_bytes(),i)[0]==29)
    for k in ['29','30']:
        data = bytearray((d/k).read_bytes())
        # Restore section-linked DYNAMIC to the same pool as DYNSYM and DT_STRTAB.
        struct.pack_into('<I',data,dh+40,sym[6])
        (d/('same'+k)).write_bytes(data)
        end = dyn[4]+dyn[5]
        data[pos:end] = data[pos+16:end]+bytes(16)
        (d/('new'+k)).write_bytes(data)
    out = dict(source=ledger['source'],native=receipt['nativeSHA'],nativeLedger=receipt['mainSHA'],
               costs=cost,audit=audit,classAcceptanceSource=sha(block.encode()),newModules={n:graph[n] for n in roots[1:]},cases={})
    sentinel = b'DESTINATION'
    for k in ['27','28','29','30','absent','same29','new29','new30']:
        f=d/k
        row=dict(source=sha(f.read_bytes()),validSource=sp.run([native,'validate',f],capture_output=True).returncode)
        if k in WIRES: assert row['source']==WIRES[k]['source']
        for force in [True,False]:
            flag='force' if force else 'run'
            dest=d/('out-'+flag)
            dest.write_bytes(sentinel)
            p=sp.run([native,*(['--force-rpath'] if force else []),'--set-rpath','RIGIN','--output',dest,f],capture_output=True,text=True)
            result=dict(status=p.returncode,error=p.stderr.strip())
            if p.returncode:
                assert dest.read_bytes()==sentinel
                result['sentinel']=True
            else:
                result['output']=sha(dest.read_bytes())
                v=sp.run([native,'validate',dest],capture_output=True)
                result['validOutput']=v.returncode
                if k in ('new29','new30') or k=='30' and force:
                    result['reader']=run(sdk/'lean','--run','Probe.lean',f,dest,flag)
                result['changedBytes']=[[i,a,b] for i,(a,b) in enumerate(zip(f.read_bytes(),dest.read_bytes())) if a!=b]
            row[flag]=result
        if k=='new29':
            # Here the forced command refused. Apply the forced admission projection
            # to the actual *unforced* output as an explicitly counterfactual probe.
            row['forceComparedToUnforcedOutput']=run(sdk/'lean','--run','Probe.lean',f,d/'out-run','force')
            code="import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())"
            loader_env=os.environ | {'LD_LIBRARY_PATH':str(d)}
            row['loadedWithEnrolledDependency']=[sp.check_output([sys.executable,'-c',code,str(path)],env=loader_env,text=True).strip() for path in (f,d/'out-run')]
        if k=='29':
            # The historical research edit only changes tag and value. Probe its actual correlated authorities.
            b=bytearray(f.read_bytes());struct.pack_into('<QQ',b,pos,15,29);candidate=d/'research-output';candidate.write_bytes(b)
            assert sha(b)==WIRES[k]['output']
            row['researchCandidate']=run(sdk/'lean','--run','Probe.lean',f,candidate,'force')
        out['cases'][k]=row
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for f in ['native','sdk','product']: parser.add_argument('--'+f,required=True,type=Path)
    parser.add_argument('--record',action='store_true',help=argparse.SUPPRESS)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='path-pool-qualification-') as tmp:
        result=verify(Path(tmp).resolve(),args.native.resolve(),args.sdk.resolve(),args.product.resolve())
    path=HERE/'results.json'
    if args.record:
        with path.open('x') as f: f.write(json.dumps(result,indent=2)+'\n')
    else: assert result==json.loads(path.read_text())
    print(result['costs']['ForceAdmission'],result['cases']['new29'])
