"""Generate both source decoys from the unmodified APT executable; obtain outputs from the editor."""
import argparse,hashlib,json,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('apt','cli','out'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir();src=a.apt.read_bytes();h=lambda b:hashlib.sha256(b).hexdigest()
assert h(src)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
b=bytearray(src)
for i,old,new in json.loads(Path(__file__).with_name('baseline-patch.json').read_text()):
    assert b[i]==old;b[i]=new
assert h(b)=='c50dec1436b83858fdeb8522652a4c075c9480864b77238bf7b0aa83b8ec9aaa'
(a.out/'baseline').write_bytes(b)
pins=json.loads(Path(__file__).with_name('9796-repeat.json').read_text())['rows']
for length in (1540,1541):
    data=b.copy(); section=struct.unpack_from('<Q',b,40)[0]+26*64
    pos=65680+struct.unpack_from('<I',b,section)[0]
    assert b[pos:pos+14]==b'.gnu_debuglink'
    assert data[2016:3719].index(b'GLIBCXX_3.4.32\x00')==1540
    data[pos:pos+8]=b'.dynstr\x00'
    struct.pack_into('<I',data,section+4,3)
    struct.pack_into('<QQ',data,section+24,11000,length)
    struct.pack_into('<Q',data,64984,1540)
    d=a.out/('decoy-'+str(length)); d.mkdir(); inp=d/'input'; out=d/'output'
    inp.write_bytes(data);inp.chmod(0o755)
    assert h(data)==pins[str(length)]['original']['sha']
    subprocess.run([a.cli,'--set-rpath','GLIBCXX_3.4.32','--output',out,inp],check=True)
    assert h(out.read_bytes())==pins[str(length)]['first']['sha'] and inp.read_bytes()==data
