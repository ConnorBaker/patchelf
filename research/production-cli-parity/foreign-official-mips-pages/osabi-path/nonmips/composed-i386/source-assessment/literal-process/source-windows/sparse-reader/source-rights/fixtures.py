"""Build separate file declarations and runtime NOTE windows from the upstream ELF32."""
import hashlib
from pathlib import Path
import struct
import subprocess

def build(repo, out):
    source = subprocess.check_output(["git","-C",repo,"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
    assert hashlib.sha256(source).hexdigest()=="abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    (out/"upstream").write_bytes(source)
    for label,offset,length,delta in [
        ("split",1508,40,4096),("direct",1508,40,4096),("split-PHT",100,52,0),
        ("double",1508,40,4096),("abi-active-7",0,16,0),("abi-active-8",8,16,0),
    ]:
        buf=bytearray(source)
        address=0x8048000+offset+delta
        row=struct.pack("<8I",4,offset if label=="direct" else 328,address,address,length,length,4,4)
        buf[212:244]=row
        if label=="double":
            buf[244:276]=row
        (out/label).write_bytes(buf)
    buf=bytearray(source)
    buf[328:396]=bytes(68)
    struct.pack_into("<III",buf,328,6,4,0x63a86cb6)
    buf[340:346]=b"NixOS\0"
    (out/"cache").write_bytes(buf)
