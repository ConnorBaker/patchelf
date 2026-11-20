"""Reopen each nominal and process-selected ELF64 program table after a RUNPATH edit."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess

def sha(b):
    return hashlib.sha256(b).hexdigest()

def execute(args):
    r = subprocess.run(args, capture_output=True, timeout=30)
    return (r.returncode, r.stdout, r.stderr)

def observe(data):
    off, = struct.unpack_from('<Q', data, 32)
    width, count = struct.unpack_from('<HH', data, 54)
    rows = [struct.unpack_from('<IIQQQQQQ', data, off+i*width) for i in range(count)]
    loads = [row for row in rows if row[0] == 1]
    base = min(row[3] // 4096 * 4096 for row in loads)
    owners = [(row[3]+off-row[2], row[1]) for row in loads
              if row[2] <= off and off + width*count <= row[2]+row[5]]
    phdrs = [(row[2], row[3], row[5]) for row in rows if row[0] == 6]
    return dict(offset=off, width=width, count=count, base=base,
                expected_aux=base + off, owners=owners, pt_phdr=phdrs)

def run_case(label, original, runner, check_aux):
    case = a.out / label
    case.mkdir()
    source = case/'source'
    source.write_bytes(original)
    source.chmod(0o755)
    outputs = {}
    for name, writer in [('before', a.before), ('after', a.after)]:
        target = case/name
        status, _, error = execute([writer, '--set-rpath', '/lib/'+'r'*200, '--output', target, source])
        assert status == 0, error
        data = target.read_bytes()
        geom = observe(data)
        rc, stdout, stderr = execute(runner+[target])
        result = dict(geom, sha256=sha(data), file_size=len(data), guest=[rc, stdout.decode(), stderr.decode()])
        if check_aux:
            rc, reply, err = execute([a.qemu,'-L',a.aux_sysroot,target])
            addr = int.from_bytes(reply[:8],'little')
            sl = geom['offset']
            result['actual_aux'] = [rc,addr,reply[8:] == data[sl:sl+120],err.decode()]
        outputs[name] = result
    assert source.read_bytes() == original
    src_status, src_stdout, _ = execute(runner+[source])
    return dict(original=sha(original), source_guest=[src_status,src_stdout.decode()], outputs=outputs)

parser = argparse.ArgumentParser(description=__doc__)
for key in ['x86','qemu','sysroot','aux-sysroot','before','after','out']:
    parser.add_argument('--'+key,type=Path,required=True)
a=parser.parse_args()
a.out.mkdir()
x86=a.x86.read_bytes()
runner=[a.qemu,'-L',a.sysroot]
def fixture(name):
    return gzip.decompress((Path(__file__).parent / (name + '.elf.gz')).read_bytes())

cases={'x86':run_case('x86',x86,runner,True),
       'aarch64':run_case('aarch64',fixture('arm-lld'),[],False),
       'x86_mold':run_case('x86_mold',fixture('x86-mold'),runner,True),
       'arm_mold':run_case('arm_mold',fixture('arm-mold'),[],False)}
# Increasing the declared SHT file offset independently of all runtime VAs
# makes the file bound dominate the lower-bound equation.
shoff,=struct.unpack_from('<Q', x86,40)
sw,sc=struct.unpack_from('<HH', x86,58)
far=bytearray(x86)
new_off=(len(far)+0x9000+4095)//4096*4096
far.extend(bytes(new_off-len(far)))
far.extend(x86[shoff:shoff+sw*sc])
struct.pack_into('<Q',far,40,new_off)
cases['file_floor']=run_case('file_floor',bytes(far),runner,True)
# Extend only the last LOAD's zero-fill interval to cross the padding budget.
off,=struct.unpack_from('<Q',x86,32)
pw,pc=struct.unpack_from('<HH',x86,54)
last=max(i for i in range(pc) if struct.unpack_from('<I',x86,off+i*pw)[0]==1)
memory=bytearray(x86)
struct.pack_into('<Q',memory,off+pw*last+40,12*1024*1024)
cases['large_bss']=run_case('large_bss',bytes(memory),runner,True)
assert all(c['source_guest']==[0,'42'] for c in cases.values())
for name in ['x86','file_floor']:
    row=cases[name]['outputs']['after']
    assert row['guest']==[0,'42',''] and row['actual_aux'][:3]==[0,row['expected_aux'],True]
assert cases['aarch64']['outputs']['after']['guest']==[0,'42','']
assert cases['large_bss']['outputs']['before']['sha256']==cases['large_bss']['outputs']['after']['sha256']
(a.out/'results.json').write_text(json.dumps(dict(before=sha(a.before.read_bytes()),after=sha(a.after.read_bytes()),cases=cases),indent=2)+'\n')
