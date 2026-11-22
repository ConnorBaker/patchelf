"""Compare the actual installed zstd guest under two controlled one-byte DT value changes."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import resource
import struct
import subprocess
import sys
import tempfile

def sha(b):return hashlib.sha256(b).hexdigest()
def field(b,tag):
    shoff=struct.unpack_from('<Q',b,40)[0]
    ents,count=struct.unpack_from('<HH',b,58)
    sections=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*ents) for i in range(count)]
    row=next(s for s in sections if s[1]==6)
    for off in range(row[4],row[4]+row[5],row[9]):
        typ,val=struct.unpack_from('<QQ',b,off)
        if typ==0:break
        if typ==tag:return off+8,val
    raise ValueError(tag)
def run(src,clean):
    shard=clean.read_bytes()
    cases={'original':(src.read_bytes(),None),'clean':(shard,None)}
    for name,id in [('FLAGS_1',0x6ffffffb),('INIT',12)]:
        off,val=field(shard,id); b=bytearray(shard); b[off]^=1
        cases[name]=(bytes(b),dict(offset=off,old=val,new=val^1))
    values={}
    with tempfile.TemporaryDirectory() as d:
        for name,(b,delta) in cases.items():
            f=Path(d)/name;f.write_bytes(b)
            child=subprocess.run([sys.executable,__file__,'--guest',f],capture_output=True,text=True,env={"PATH":os.defpath,"LC_ALL":"C"})
            values[name]=dict(sha256=sha(b),change=delta,status=child.returncode,version=child.stdout.strip())
    return values
if __name__=='__main__':
    if sys.argv[1]=='--guest':
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        binary=ctypes.CDLL(str(Path(sys.argv[2]).resolve()))
        get=binary.ZSTD_versionNumber;get.restype=ctypes.c_uint
        print(get())
    else:
        print(json.dumps(run(*map(Path,sys.argv[1:])),indent=2))
