"""Replay actual Lean source admissions, direct activation and runtime-only removal."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ['imports', 'sources', 'lake', 'mathlib', 'pristine', 'provider_removed', 'sectionless', 'out']:
        parser.add_argument('--'+key.replace('_', '-'), type=Path, required=True)
    a = parser.parse_args()
    a.out.mkdir(parents=True, exist_ok=False)
    inputs = a.out/'inputs'
    outputs = a.out/'outputs'
    inputs.mkdir()
    outputs.mkdir()
    report = {'status': 'running', 'runs': [], 'scope': 'Actual source qualification and emitted byte interpretation; no native ELF execution.'}
    save = lambda: (a.out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    allowed = ['PATH', 'HOME', 'USER', 'LOGNAME', 'LANG', 'LC_ALL', 'TERM', 'TMPDIR']
    env = {k: os.environ[k] for k in allowed if k in os.environ}
    env['LEAN_PATH'] = str(a.imports.resolve())
    def run(label, module, input_file, args=(), expected_error=None, expected_stdout='', expected_bytes=None):
        before = input_file.read_bytes()
        output = outputs/(label+'.elf') if module in ['DirectMain', 'RemovePathMain', 'RuntimeRemovalMain'] else None
        params = [str(input_file.resolve())] + ([str(output.resolve())] if output else []) + list(args)
        p = subprocess.run([str(a.lake.resolve()), 'env', 'lean', '-DmaxHeartbeats=200000', '--run',
                            str((a.sources/(module+'.lean')).resolve()), *params],
                           cwd=a.mathlib.resolve(), env=env, capture_output=True, text=True)
        item = {'label':label, 'module':module, 'input_sha256':sha(before), 'request':list(args),
                'exit':p.returncode, 'stdout':p.stdout, 'stderr':p.stderr,
                'output_sha256':sha(output.read_bytes()) if output and output.exists() else None}
        report['runs'].append(item)
        save()
        assert input_file.read_bytes() == before, label+' changed its input'
        if expected_error is not None:
            assert p.returncode == 1 and p.stdout == '' and p.stderr == 'uncaught exception: '+expected_error+'\n', item
            assert not output or not output.exists(), label+' wrote a refused output'
        else:
            assert p.returncode == 0 and not p.stderr and p.stdout == expected_stdout, item
            if expected_bytes is not None:
                assert output.read_bytes() == expected_bytes, label+' output differs'
        return output
    def read_input(path, expected):
        data=path.read_bytes()
        assert sha(data)==expected, str(path)+' hash mismatch'
        return data
    true = read_input(a.pristine, 'a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88')
    provider = read_input(a.provider_removed, '1ba398e0f24005dd6e2d4a41af9faf46efad162aa6ee42ce2eefeb02fed9a868')
    sectionless = read_input(a.sectionless, '9a19c1abd2a2a45419bb2b2cabe3f6e1ae4971226c1fe4a33d239e17626a4b34')
    def geometry(data):
        assert data[:6]==b'\x7fELF\x02\x01'
        q=lambda off: struct.unpack_from('<Q',data,off)[0]
        h=lambda off: struct.unpack_from('<H',data,off)[0]
        programs=[q(32)+i*h(54) for i in range(h(56))]
        dynamic=[p for p in programs if struct.unpack_from('<I',data,p)[0]==2]
        assert len(dynamic)==1
        d=dynamic[0]
        rows=[(q(q(d+8)+16*i),q(q(d+8)+16*i+8)) for i in range(q(d+32)//16)]
        n=next(i for i,(tag,_) in enumerate(rows) if tag==0)
        return d,q(d+8),q(d+16),rows,n
    def active(data,tag):
        _,base,_,_,n=geometry(data)
        b=bytearray(data)
        struct.pack_into('<Q',b,base+16*n,tag)
        return bytes(b)
    def removed(data):
        _,base,_,rows,n=geometry(data)
        assert rows[n-1][0] in [15,29]
        b=bytearray(data)
        struct.pack_into('<Q',b,base+16*(n-1),0)
        return bytes(b)
    witness='source witness accepted\n'
    run('pristine-source-witness','DirectSlotWitness',a.pristine,['runpath',''],expected_stdout=witness)
    first=run('pristine-direct','DirectMain',a.pristine,['runpath',''],expected_bytes=active(true,29))
    run('provider-source-witness','DirectSlotWitness',a.provider_removed,['rpath','$ORIGIN/first'],expected_stdout=witness)
    run('provider-direct','DirectMain',a.provider_removed,['rpath','$ORIGIN/first'],expected_bytes=active(provider,15))
    run('pristine-remove-resources','RuntimeRemovalSourceMain',first,expected_stdout='sourceResources=true;liveRows=28;kept=27\n')
    run('pristine-remove','RemovePathMain',first,expected_bytes=true)
    run('pristine-remove-meaning','RuntimeRemovalMain',first,expected_stdout='sameSize=true;runtimeMeaning=true\n',expected_bytes=true)
    b=bytearray(first.read_bytes())
    struct.pack_into('<Q',b,40,0)
    struct.pack_into('<HHH',b,58,0,0,0)
    ownless=inputs/'own-sectionless.elf'
    ownless.write_bytes(b)
    expected=removed(b)
    run('own-sectionless-resources','RuntimeRemovalSourceMain',ownless,expected_stdout='sourceResources=true;liveRows=28;kept=27\n')
    run('own-sectionless-remove','RemovePathMain',ownless,expected_bytes=expected)
    run('own-sectionless-meaning','RuntimeRemovalMain',ownless,expected_stdout='sameSize=true;runtimeMeaning=true\n',expected_bytes=expected)
    run('sectionless-resources','RuntimeRemovalSourceMain',a.sectionless,expected_stdout='sourceResources=true;liveRows=28;kept=27\n')
    run('sectionless-remove','RemovePathMain',a.sectionless,expected_bytes=removed(sectionless))
    run('sectionless-meaning','RuntimeRemovalMain',a.sectionless,expected_stdout='sameSize=true;runtimeMeaning=true\n',expected_bytes=removed(sectionless))
    _,base,address,rows,n=geometry(true)
    q=lambda off:struct.unpack_from('<Q',true,off)[0]
    h=lambda off:struct.unpack_from('<H',true,off)[0]
    sht=[q(40)+i*h(58) for i in range(h(60))]
    dynamic=next(s for s in sht if struct.unpack_from('<I',true,s+4)[0]==6)
    narrow=bytearray(true)
    struct.pack_into('<Q',narrow,dynamic+32,(n+1)*16)
    f=inputs/'narrow-sht.elf'
    f.write_bytes(narrow)
    run('narrow-direct','DirectMain',f,['runpath',''],expected_error='both DYNAMIC views need a following slot')
    run('narrow-witness','DirectSlotWitness',f,['runpath',''],expected_error='insufficient source SHT_DYNAMIC capacity')
    alias=bytearray(true)
    gi=next(i for i,(tag,_) in enumerate(rows[:n]) if tag==3)
    struct.pack_into('<Q',alias,base+gi*16+8,address+n*16)
    f=inputs/'got-tag-alias.elf'
    f.write_bytes(alias)
    run('alias-direct','DirectMain',f,['runpath',''],expected_error='candidate tag overlaps an elected source observation')
    run('alias-witness','DirectSlotWitness',f,['runpath',''],expected_error='source range overlaps candidate tag')
    assert a.pristine.read_bytes()==true and a.provider_removed.read_bytes()==provider and a.sectionless.read_bytes()==sectionless
    report['status']='pass'
    save()
    print(a.out/'report.json')


if __name__=='__main__':
    main()
