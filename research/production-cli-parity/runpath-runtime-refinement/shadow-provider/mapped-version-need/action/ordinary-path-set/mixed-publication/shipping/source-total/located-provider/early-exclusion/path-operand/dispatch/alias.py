"""Read the exact four ELF32 images in Alternative.lean."""
import os
from pathlib import Path
import struct
import subprocess
import sys
import hashlib
from examples import create
base,editor,upstream=map(lambda x:Path(x).resolve(),sys.argv[1:])
create(base)
source=(base/'linked-audit').read_bytes()
assert hashlib.sha256(source).hexdigest()=='d510ef4c9435e62edfac3091cc38871012d67b6bc11cadab99ae9dc1a59e2fe0'
(base/'6ffffefc.linked').write_bytes(source)
def rename(binary,output):
    subprocess.run([binary,'--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','foo.so',
                    '--output',base/output,base/'6ffffefc.linked'],check=True)
rename(editor,'6ffffefc.linked.foo.so.out')
rename(upstream,'upstream.out')
alt=bytearray(source)
for offset in [0x1000,0x5000]:alt[offset+31:offset+38]=b'foo.so\0'
for offset in [16216,21924,28504]:struct.pack_into('<I',alt,offset,31)
(base/'alternative.out').write_bytes(alt)
(base/'alternative.out').chmod(0o755)
assert hashlib.sha256(alt).hexdigest()=='54dc0b467e1e37fa03c73c33681ab9235c8abca252b635c558f9d8488a7f3183'
