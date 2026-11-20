"""Exercise competing ELF reader errors on the published AArch64 apt fixture."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess

cli = ArgumentParser(description=__doc__)
for name in ('source', 'lake', 'mathlib', 'cli', 'imports', 'out'):
    cli.add_argument('--'+name, type=Path, required=True)
args = cli.parse_args()
src = args.source.read_bytes()
def digest(data):
    return sha256(data).hexdigest()
assert digest(src) == '83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
assert src[4:6] == b'\x02\x01'
phoff, = struct.unpack_from('<Q', src, 32)
phnum, = struct.unpack_from('<H', src, 56)
ph = [(phoff+56*i,struct.unpack_from('<II6Q',src,phoff+56*i)) for i in range(phnum)]
dynamic, = [r for _,r in ph if r[0]==2]
note, = [off for off,r in ph if r[0]==4]
load = next(off for off,r in ph if r[0]==1)
tags = {}
for off in range(dynamic[2],dynamic[2]+dynamic[5],16):
    tag, = struct.unpack_from('<Q',src,off)
    if not tag:
        break
    tags.setdefault(tag,[]).append(off)
syment, = tags[11]
debug, = tags[21]

def word(offset, old, new, width=8):
    assert int.from_bytes(src[offset:offset+width],'little')==old
    return offset,old.to_bytes(width,'little'),new.to_bytes(width,'little')
duplicate = word(note,4,2,4)
invalid_load = word(load+40,ph[2][1][6],0)
invalid_sections = word(40,int.from_bytes(src[40:48],'little'),2**64-1)
small_syment = word(syment+8,24,3)
unsupported = word(debug,21,17)
ambiguous = word(debug,21,6)
cases = [
    ('invalid-load-and-duplicate-owner',[invalid_load,duplicate],'invalid LOAD extent in runtime profile'),
    ('duplicate-owner',[duplicate],'runtime profile requires one PT_DYNAMIC'),
    ('unsupported-and-bad-syment',[unsupported,small_syment],'REL/RELR/packed relocations outside supported profile'),
    ('bad-syment-and-invalid-sections',[small_syment,invalid_sections],'requires DT_SYMENT=24'),
    ('ambiguous-symbol-and-invalid-sections',[ambiguous,invalid_sections],'ambiguous runtime dynamic selector'),
    ('invalid-sections',[invalid_sections],''),
]
args.out.mkdir(parents=True,exist_ok=False)
def run(case):
    name,changes,first = case
    raw = bytearray(src)
    for offset,old,new in changes:
        assert raw[offset:offset+len(old)] == old
        raw[offset:offset+len(old)] = new
    work=args.out/name
    work.mkdir()
    inp,mid,out = (work/f for f in ('source','middle','output'))
    inp.write_bytes(raw)
    mid.write_bytes(b'existing-middle')
    out.write_bytes(b'existing-output')
    cmd=subprocess.run([args.lake,'env','lean','-DwarningAsError=true','--run',args.cli,inp,'shared',mid,out],env=dict(os.environ,LEAN_PATH=str(args.imports)),cwd=args.mathlib,capture_output=True,text=True,timeout=180)
    assert cmd.returncode==1 and not cmd.stdout and 'stored/vacant: '+first in cmd.stderr,(name,cmd.stderr)
    assert mid.read_bytes()==b'existing-middle' and out.read_bytes()==b'existing-output' and inp.read_bytes()==raw
    return {'case':name,'source':digest(raw),'diagnostic':cmd.stderr.rstrip(),'destinations_retained':True}
with ThreadPoolExecutor(2) as workers:
    print(json.dumps(list(workers.map(run,cases)),indent=2))
