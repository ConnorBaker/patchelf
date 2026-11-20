"""Construct the nine original-file resource controls from the recorded renamed apt."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

parser=argparse.ArgumentParser(__doc__)
parser.add_argument('renamed_apt',type=Path)
parser.add_argument('out',type=Path)
args=parser.parse_args()
expected={x['key']:x['source'] for x in json.loads((Path(__file__).parent/'controls.json').read_text())}
src=args.renamed_apt.read_bytes()
read=lambda fmt,pos:struct.unpack_from(fmt,src,pos)[0]
ph=read('<Q',32)
headers=list(range(ph,ph+56*read('<H',56),56))
dyn=next(k for k in headers if read('<I',k)==2)
observer=next(k for k in headers if read('<I',k)==4)
file=read('<Q',dyn+8)
addr=read('<Q',dyn+16)
size=read('<Q',dyn+32)
slot=next(k for k in range(file,file+size,16) if read('<Q',k)==0)
args.out.mkdir(parents=True,exist_ok=False)
for name,offset,width,value in [
    ('header-ident',0,16,0),('program-cell',dyn+8,8,0),('zero-in-tag',slot+3,0,0),
    ('zero-at-eof',len(src),0,0),('zero-past-eof',len(src)+1,0,0),
    ('tag-conflict',slot,1,0),('tag-equal-byte',slot+1,1,0),
    ('index-equal',slot+8,8,1508),('index-conflict',slot+8,8,37)]:
    data=bytearray(src)
    va=addr+offset-file
    struct.pack_into('<IIQQQQQQ',data,observer,0x6ffea000,4,offset,va,va,width,width,1)
    struct.pack_into('<Q',data,slot+8,value)
    assert hashlib.sha256(data).hexdigest()==expected[name],name
    (args.out/name).write_bytes(data)
