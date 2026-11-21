"""Rebuild the changed VM closure and check both actual object comparison paths."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
records = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
expected = json.loads((here/'results.json').read_text())['cases']
changed = ['ObjectPieces','ClassObjects','MappedRequirements','PathVersionNeeds',
           'MappedPathSet','ClassSymbolVersions','PathVersionPlacement']
parser = argparse.ArgumentParser(description=__doc__)
for arg in ('sdk','lib','reference','z','zstd'):
    parser.add_argument('--'+arg, type=Path, required=True)
a = parser.parse_args()
sdk,base,reference,z,zstd = (x.resolve() for x in (a.sdk,a.lib,a.reference,a.z,a.zstd))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(reference)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
assert sha(zstd)=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
with tempfile.TemporaryDirectory(prefix='object-piece-replay-') as tmp:
    d = Path(tmp)
    src = d/'lean'
    elf = src/'Patchelf/Elf'
    elf.mkdir(parents=True)
    lib = d/'lib'
    lib.mkdir()
    env = os.environ | {'LEAN_PATH':str(lib),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def run(*argv, cwd=src):
        return subprocess.check_output(argv,cwd=cwd,env=env,text=True)
    for name,r in records.items():
        rel = Path(name.replace('.','/'))
        file = src/rel.with_suffix('.lean')
        if name != 'Patchelf.Elf.ObjectPieces':
            file.parent.mkdir(exist_ok=True,parents=True)
            file.write_bytes(subprocess.check_output(['git','show','18a66998a:lean/'+str(file.relative_to(src))],cwd=here))
        if rel.name in changed:
            continue
        assert sha(file)==r['sourceSHA'],name
        for ext,h in r['facets'].items():
            imported=(lib/rel).with_suffix(ext)
            imported.parent.mkdir(parents=True,exist_ok=True)
            original=(base/rel).with_suffix(ext)
            assert sha(original)==h,name
            imported.symlink_to(original)
    shutil.copyfile(here/'ObjectPieces.lean',elf/'ObjectPieces.lean')
    run('git','apply','--whitespace=error',here/'product.patch',cwd=d)
    for n in changed:
        m = 'Patchelf.Elf.'+n
        r = records[m]
        file = elf/(n+'.lean')
        assert sha(file)==r['sourceSHA'],n
        run(sdk/'lean','-DwarningAsError=true','-o',lib/'Patchelf/Elf'/(n+'.olean'),file.relative_to(src))
        for ext,h in r['facets'].items():
            assert sha(lib/'Patchelf/Elf'/(n+ext)) == h,(n,ext)
        deps = run(sdk/'lean','--deps',file.relative_to(src)).splitlines()
        direct = [str(Path(x).relative_to(lib))[:-6].replace('/','.') for x in deps if Path(x).is_relative_to(lib)]
        assert direct==r['direct'],n
    for m in ('ObjectPieces','PathVersionPlacement'):
        run(sdk/'leanchecker','Patchelf.Elf.'+m)
    files = {}
    for n in ('file-prefix','upstream','changed'):
        files[n]=d/(n+'.so')
    with tarfile.open(here.parent/'native-split-zero/fixture-inputs.tar.gz') as archive:
        files['file-prefix'].write_bytes(archive.extractfile('file-prefix.so').read())
    run(reference,'--force-rpath','--set-rpath','$ORIGIN/lib','--output',files['upstream'],files['file-prefix'])
    bs=bytearray(files['upstream'].read_bytes())
    ph,=struct.unpack_from('<Q',bs,32)
    width,count=struct.unpack_from('<HH',bs,54)
    cell,=[i for i in range(ph,ph+width*count,width) if struct.unpack_from('<II6Q',bs,i)==(1,6,0,0x120000,0x120000,4,2**20,65536)]
    struct.pack_into('<Q',bs,cell+32,3)
    files['changed'].write_bytes(bs)
    for f in files.values():
        assert sha(f)==expected['source'][f.name]
    def test(n,*args):
        output=run(sdk/'lean','-DwarningAsError=true','--run',here/(n+'.lean'),*args)
        print(output.strip(),flush=True)
        return output
    observed=test('Probe',*files.values()).splitlines()
    assert 'retained=Except.ok () direct=Except.ok () check=true' in observed[0]
    assert 'retained=Except.error "initial object data changed" direct=Except.error "initial object data changed" check=false' in observed[1]
    test('Controls',zstd)
    test('EmptyMismatch',files['file-prefix'])
    test('Paired',z,zstd)
    test('Cost',files['file-prefix'])
    for n,f in files.items():
        test('Oracle',f,d/('dump-'+n))
    assert {f.name:sha(f) for f in d.glob('dump-*')}==expected['payload']
