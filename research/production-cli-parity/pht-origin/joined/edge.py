"""Move only the last LOAD's BSS end across the realization budget, byte by byte."""
import hashlib
import json
import struct
import subprocess
import sys
from pathlib import Path

source, prior, writer, qemu, sysroot, auxroot, output = map(Path, sys.argv[1:])
data = source.read_bytes()
phoff, = struct.unpack_from('<Q', data, 32)
width, count = struct.unpack_from('<HH', data, 54)
rows = [struct.unpack_from('<IIQQQQQQ', data, phoff+i*width) for i in range(count)]
last = max(i for i,row in enumerate(rows) if row[0] == 1)
base = min(row[3] for row in rows if row[0] == 1)
file_floor = len(data)
request = '/lib/'+'r'*200
results = {}
for delta in (-1, 0, 1):
    label = 'budget'+str(delta)
    folder = output / label
    folder.mkdir()
    sample = bytearray(data)
    size = base + file_floor + 4*1024*1024 + delta - rows[last][3]
    struct.pack_into('<Q', sample, phoff+width*last+40, size)
    src = folder / 'source'
    src.write_bytes(sample)
    src.chmod(0o755)
    def run(args):
        return subprocess.run(args, capture_output=True, timeout=30)
    original = run([qemu,'-L',sysroot,src])
    assert (original.returncode, original.stdout) == (0,b'42')
    result = {}
    for label,editor in [('before',prior),('after',writer)]:
        target = folder / label
        res = run([editor,'--set-rpath',request,'--output',target,src])
        assert res.returncode == 0, res.stderr
        target_data = target.read_bytes()
        actual = run([qemu,'-L',sysroot,target])
        aux = run([qemu,'-L',auxroot,target])
        pos, = struct.unpack_from('<Q',target_data,32)
        assert len(aux.stdout)==128 and aux.returncode==0
        result[label] = dict(guest=actual.returncode,stdout=actual.stdout.decode(),
            offset=pos,size=len(target_data),digest=hashlib.sha256(target_data).hexdigest(),
            actualAux=int.from_bytes(aux.stdout[:8],'little'),
            matches=aux.stdout[8:]==target_data[pos:pos+120])
    assert src.read_bytes() == sample
    results[str(delta)] = dict(source=hashlib.sha256(sample).hexdigest(),lastMemorySize=size,
                               sourceGuest=original.returncode,outputs=result)
print(json.dumps(results,indent=2))
