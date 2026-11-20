"""Compare published extents, NULL coverage and preserved destinations after an independent size or byte edit."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path

def sha(data):
    return hashlib.sha256(data).hexdigest()

def table_positions(data):
    def field(fmt, pos):
        return struct.unpack_from('<' + fmt, data, pos)[0]
    ph = next(p for p in range(field('Q',32), field('Q',32)+56*field('H',56),56) if field('I',p)==2)
    sh = next(p for p in range(field('Q',40), field('Q',40)+64*field('H',60),64) if field('I',p+4)==6)
    return ph, sh

def observe(data):
    ph, sh = table_positions(data)
    selections = [(ph+8, ph+32), (sh+24, sh+32)]
    result = []
    for start, size in selections:
        base, n = [struct.unpack_from('<Q', data, p)[0] for p in (start,size)]
        tags = [struct.unpack_from('<Q',data,base+i*16)[0] for i in range(n//16)]
        result.append(dict(base=base,bytes=n,firstNull=tags.index(0) if 0 in tags else None))
    return dict(tables=result,pMem=struct.unpack_from('<Q',data,ph+40)[0])

p = argparse.ArgumentParser()
for arg in ('source','prior','editor','work'):
    p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args()
a.work.mkdir()
original=a.source.read_bytes()
ph,sh=table_positions(original)
assert observe(original)['tables'][0]['bytes']==528
records={}
for fs,ms,ss,tail in [(512,512,528,0),(528,528,528,0),(528,544,528,0),(528,528,543,0),
    (528,528,544,0),(543,544,544,0),(544,528,528,0),(544,543,544,0),(544,544,544,0),
    (545,545,545,0),(528,528,528,1),(528,528,528,16),(528,528,528,17)]:
    tag=f'{fs}-{ms}-{ss}-{tail}'
    b=bytearray(original)
    for addr,x in ((ph+32,fs),(ph+40,ms),(sh+32,ss)):
        struct.pack_into('<Q',b,addr,x)
    if tail:
        offset=struct.unpack_from('<Q',b,ph+8)[0]
        b[offset+528+tail-1]^=1
    src=a.work/(tag+'.input')
    src.write_bytes(b)
    rows=[]
    for exe in [a.prior,a.editor]:
        dst=a.work/(tag+'.'+str(len(rows)))
        dst.write_bytes(b'sentinel')
        proc=subprocess.run([exe,'--set-rpath','libc.so.6','--output',dst,src],capture_output=True)
        out=dst.read_bytes()
        assert src.read_bytes()==b
        if proc.returncode:
            assert out==b'sentinel'
        rows.append(dict(status=proc.returncode,stdout=proc.stdout.hex(),stderr=proc.stderr.decode(),
            sha256=sha(out),observation=observe(out) if not proc.returncode else None))
    records[tag]=rows
good=records['528-528-528-0']
assert good[0]['status'] and good[1]['status']==0
assert good[1]['observation']['pMem']==544
assert all(row['bytes']==544 and row['firstNull']==33 for row in good[1]['observation']['tables'])
for negative in ('528-544-528-0','528-528-543-0','528-528-544-0','528-528-528-1','528-528-528-16'):
    assert records[negative][1]['status'],negative
print(json.dumps(dict(source=sha(original),prior=sha(a.prior.read_bytes()),editor=sha(a.editor.read_bytes()),results=records),indent=2))
