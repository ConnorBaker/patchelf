"""Discriminate raw-operand equality from loader-visible spelling on four original sources."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess

def compare(package,stage,env,fixtures):
    label=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
    driver=stage/'ModeCases.lean'
    if not driver.exists():shutil.copyfile(package/driver.name,driver)
    run=lambda cmd:subprocess.run(cmd,cwd=stage,env=env,check=True)
    run(['lean','-DwarningAsError=true',driver])
    measured={}
    for name in ['free.elf','occupied.elf','provider.elf.prepared','provider.elf.occupied']:
        src=fixtures/name
        prefix=stage/(name+'.extended')
        run(['lean','--run',driver,src,prefix])
        forced=Path(str(prefix)+'.forced');ordinary=Path(str(prefix)+'.ordinary')
        a,b=forced.read_bytes(),ordinary.read_bytes()
        offsets=[i for i,(x,y) in enumerate(zip(a,b,strict=True)) if x!=y]
        assert len(offsets)==1 and a[offsets[0]]==15 and b[offsets[0]]==29
        same=Path(str(prefix)+'.same')
        only=[i for i,(x,y) in enumerate(zip(src.read_bytes(),same.read_bytes(),strict=True)) if x!=y]
        assert len(only)==1 and src.read_bytes()[only[0]]==15 and same.read_bytes()[only[0]]==29
        measured[name]=dict(source=label(src),forced=label(forced),ordinary=label(ordinary),size=len(a),differentByte=offsets[0],sameSpellingOrdinary=label(same),originalTagByte=only[0])
    return measured
