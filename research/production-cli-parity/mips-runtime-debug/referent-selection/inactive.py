"""Challenge the historical observer with one non-active row."""
import importlib.util
from pathlib import Path
import struct
import subprocess
import sys
here=Path(__file__).resolve().parent
original,destination,suite=map(lambda x:Path(x).resolve(),sys.argv[1:])
data=bytearray(original.read_bytes())
assert data[:6]==b'\x7fELF\x01\x01'
pht=struct.unpack_from('<I',data,28)[0];stride,count=struct.unpack_from('<HH',data,42)
dynamic,=[p for i in range(count) if (p:=struct.unpack_from('<8I',data,pht+i*stride))[0]==2]
rows=[struct.unpack_from('<II',data,dynamic[1]+8*i) for i in range(dynamic[4]//8)]
i=next(i for i,row in enumerate(rows) if row[0]==0)
assert i==25 and rows[i+1]==(0,0)
addr,=[v for tag,v in rows[:i] if tag==0x70000016]
struct.pack_into('<II',data,dynamic[1]+8*(i+1),0x70000035,addr-dynamic[2]-8*(i+1))
with destination.open('xb') as f:f.write(data)
destination.chmod(0o755)
spec=importlib.util.spec_from_file_location('history',here.parent.parent/'observe-mips.py')
history=importlib.util.module_from_spec(spec);spec.loader.exec_module(history)
misread=history.mapping(destination)
assert misread['match'] and misread['slot_index']==26
for path in [original,destination]:
    view=subprocess.check_output(['readelf','-dW',path],text=True)
    assert '(MIPS_RLD_MAP)' in view and '(MIPS_RLD_MAP_REL)' not in view
# The Git-materialized fixture in run.py is data-only. Run a guest copy with the execute bit.
import tempfile
with tempfile.TemporaryDirectory() as work:
    source=Path(work)/'guest';source.write_bytes(original.read_bytes());source.chmod(0o755)
    for path in [source,destination]:
        out=subprocess.check_output([suite/'usr/bin/qemu-mipsel-static','-L',suite/'cross-mips/prefix/usr/mipsel-linux-gnu',path])
        assert out==b'Hello world\n'
print('Active reader ABS only. Historical match',misread)
