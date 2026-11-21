import struct,subprocess,os,json,sys,hashlib
from pathlib import Path
from alias_source import make
d=Path.cwd()
raw=(d/'package').read_bytes()
ext=bytearray(raw)
struct.pack_into('<II',ext,0x544+8*13,0x6ffffefb,1)
(d/'optional').write_bytes(ext)
bad=ext.copy();struct.pack_into('<I',bad,0x544+8*13+4,74);(d/'bad-index').write_bytes(bad)
for n in [7,8]:
    (d/f'alias{n}').write_bytes(make(raw,0x6ffffefb,n))
(d/'Driver.lean').write_text('import Patchelf.Main\n')
snap={}
for case,request in [('package','$ORIGIN/libs'),('optional','$ORIGIN/libs'),('bad-index','$ORIGIN/libs'),('alias7','.6'),('alias8','.6')]:
    for force in [True,False]:
        out=d/f"{case}.{str(force).lower()}.file";out.write_bytes(b'sentinel')
        cmd=['lean','--run','Driver.lean','--set-os-abi','linux',*(['--force-rpath'] if force else []),'--set-rpath',request,'--output',str(out),case]
        r=subprocess.run(cmd,capture_output=True)
        snap[str((case,force))]={'exit':r.returncode,'stdout':r.stdout.decode(),'stderr':r.stderr.decode(),'out':hashlib.sha256(out.read_bytes()).hexdigest(),'size':out.stat().st_size}
(d/'command.json').write_text(json.dumps(snap,sort_keys=True,indent=2))
