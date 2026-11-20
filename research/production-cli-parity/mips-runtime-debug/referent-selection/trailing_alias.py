"""Reopen a removed RUNPATH through the mapped MIPS DYNAMIC table."""
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from debug import inspect

seed,suite,editor,out=map(lambda v:Path(v).resolve(),sys.argv[1:])
out.mkdir()
base=seed.read_bytes()
libs=suite/'cross-mips/automake/tests'
qemu=suite/'usr/bin/qemu-mipsel-static'
root=suite/'cross-mips/prefix/usr/mipsel-linux-gnu'
for k in ['lib','transitive']:(out/k).mkdir()
for k in ['libfoo.so','libbar.so']:shutil.copy2(libs/k,out/'lib'/k)
shutil.copy2(libs/'libbar.so',out/'transitive/libbar.so')
at=0x20000; va=0x5000000; shadow=0x30000
cases={}
for m in ['single','same','different']:
    b=bytearray(base)
    for i in range(33):
        tag,value=struct.unpack_from('<II',b,at+8*i)
        if tag==15:
            struct.pack_into('<I',b,at+8*i,29)
            assert struct.unpack_from('<I',b,at+8*i+8)[0]==0
        if tag==0:break
    if m!='single':
        b[shadow:shadow+4096]=b[at:at+4096]
        struct.pack_into('<8I',b,52+10*32,1,shadow+0x900,va+0x900,va+0x900,0x700,0x700,4,4096)
        if m=='different':
            for i in range(33):
                tag,value=struct.unpack_from('<II',b,shadow+8*i)
                if tag==0x70000035:struct.pack_into('<I',b,shadow+i*8+4,(0x424000-va-8*i)%2**32)
    for op in ['source','remove']:
        p=out/f'{m}-{op}';p.write_bytes(b);p.chmod(0o755)
        c=subprocess.run([editor,'--remove-rpath',p],capture_output=True,text=True) if op=='remove' else None
        guest=subprocess.run([qemu,'-L',root,'-E',f'LD_LIBRARY_PATH={out}/transitive',p],capture_output=True,text=True)
        nominal=subprocess.check_output([editor,'--print-rpath',p],text=True).strip()
        def read_paths(read):
            rows=[]
            for tag,v in struct.iter_unpack('<II',read(va,264)):
                if not tag:break
                rows.append((tag,v))
            pool=read(dict(rows)[5],dict(rows)[10])
            return [pool[v:].split(b'\0',1)[0].decode() for tag,v in rows if tag in (15,29)]
        live=inspect(p,qemu,root,libs,0x420010,0x424000,read_paths)
        cases[f'{m}-{op}']={'edit':c and [c.returncode,c.stderr.strip()],'source_unchanged':p.read_bytes()==b,
            'printed':nominal,'observed':live['observation'],'guest':[guest.returncode,guest.stdout,guest.stderr.replace(str(p),'{file}')],
            'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
report={'editor':hashlib.sha256(editor.read_bytes()).hexdigest(),'seed':hashlib.sha256(base).hexdigest(),'cases':cases}
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
oracle=Path(__file__).with_name('trailing-5e3.json')
if oracle.exists():
    frozen=json.loads(oracle.read_text())
    assert frozen['seed']==report['seed']
    if frozen['editor']==report['editor']:assert frozen==report
for key,row in cases.items():print(key,row['edit'],row['printed'],row['observed'],row['guest'][0])
