"""Trace the two opens of one prefilled Linux pipe and identify their read requests."""
from pathlib import Path
import os
import sys
from streams import run

for label, name in zip(('upstream','previous','byte','getline','ifstream'),sys.argv[1:],strict=True):
    read,write=os.pipe()
    with os.fdopen(read,'rb',buffering=0) as pipe, os.fdopen(write,'wb',buffering=0) as writer:
        payload=b'\n'+b' '*4095+b'old_api new_api\n\n'
        assert writer.write(payload)==len(payload)
        writer.close()
        traced=run('strace','-f','-s','18','-yy','-e','trace=read,openat',Path(name).resolve(),
                   '--rename-dynamic-symbols','/dev/stdin','--rename-dynamic-symbols','/dev/stdin',
                   '--version',stdin=pipe,check=True)
        rows=[line for line in traced.stderr.decode().splitlines() if 'read(' in line and '<pipe:[' in line]
        assert rows,label
        print(label,*rows,sep='\n')
