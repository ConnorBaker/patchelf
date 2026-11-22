"""Recover the seven frozen cases using the selected executable and fixture sources."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess

p=argparse.ArgumentParser()
for key in ['repository','selected-native','installed-libzstd','out']:
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args(); out=a.out.resolve();out.mkdir(exist_ok=False)
here=Path(__file__).resolve().parent
selected=next(x for x in here.parents if x.name=='selected')
controls=runpy.run_path(str(selected/'flag-publication/replay.py'))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.selected_native)=='671540d7e91606f62a24098aa30b87bc8998a64d108d6c86b23e89d2d594d3e3'
assert sha(a.installed_libzstd)==controls['SOURCE']
data=controls['zero_comment'](a.installed_libzstd.read_bytes())
for n in (40,43):
    (out/str(n)).write_bytes(controls['with_os'](data,n,1))
packed=subprocess.check_output(['git','show','411ec78a6:lean/tests/fixtures/init-source.so.gz'],cwd=a.repository)
(out/'init').write_bytes(gzip.decompress(packed))
for src,dest in [('init','init-out'),('40','out40'),('43','out43')]:
    subprocess.run([a.selected_native.resolve(),'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',out/dest,out/src],check=True)
data=bytearray((out/'init-out').read_bytes()); sh,=struct.unpack_from('<Q',data,40)
width,count,strings=struct.unpack_from('<HHH',data,58); pool,=struct.unpack_from('<Q',data,sh+width*strings+24)
offsets={}
for i in range(count):
    row=sh+width*i;index,=struct.unpack_from('<I',data,row)
    label=data[pool+index:data.index(0,pool+index)].decode();offsets[label]=row+24
assert struct.unpack_from('<QQ',data,offsets['.comment'])==(65536,45)
text,=struct.unpack_from('<Q',data,offsets['.text']);assert text==824
struct.pack_into('<Q',data,offsets['.comment'],text);(out/'overlap').write_bytes(data)
mutant=bytearray((out/'init').read_bytes());struct.pack_into('<I',mutant,0x1b8,97)
(out/'other-pool').write_bytes(mutant)
known=json.loads((here.parent/'result.json').read_text())['inputSHA']
assert {p.name:sha(p) for p in out.iterdir()}==known
