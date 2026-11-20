"""Independent feasibility check for removal from the two mapped DYNAMIC tables."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

p=argparse.ArgumentParser(description=__doc__)
for n in ("fixtures","out","qemu","sysroot","editor"):
    p.add_argument(n,type=Path)
a=p.parse_args()
a.out.mkdir(exist_ok=False)
for name in ("a","b"):
    shutil.copytree(a.fixtures/name,a.out/name)
env={"PATH":"/usr/bin:/bin","LANG":"C"}
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def rows(raw,base):
    values=[]
    for pos in range(base,base+160,8):
        row=struct.unpack_from("<II",raw,pos)
        if row[0]==0:
            return values,row
        values.append(row)
    raise ValueError("missing terminator")
def observe(path):
    raw=path.read_bytes()
    result=[]
    for extra in ([],["-E","LD_LIBRARY_PATH="+str(a.out.resolve()/"a")]):
        proc=subprocess.run([a.qemu,"-L",a.sysroot,*extra,path],env=env,capture_output=True,timeout=30)
        result.append(proc.returncode)
    symbols=subprocess.check_output(["readelf","-sW",path],text=True)
    return dict(sha=sha(path),section=rows(raw,0x3f54)[0],mapped=rows(raw,0x6f54)[0],
                cli=subprocess.check_output([a.editor,"--print-rpath",path],text=True).strip(),
                worlds=result,symbol7=[s.split()[-1] for s in symbols.splitlines() if s.strip().startswith("7:")])
record={}
for name in ("aa","ab","ba","bb"):
    src=a.out/name
    shutil.copy2(a.fixtures/name,src)
    entry=dict(source=observe(src))
    output=a.out/(name+"-cli")
    output.write_bytes(b"sentinel")
    proc=subprocess.run([a.editor,"--remove-rpath","--output",output,src],capture_output=True)
    entry["public_removal"]=dict(status=proc.returncode,error=proc.stderr.decode().strip(),
                                 sentinel=output.read_bytes()==b"sentinel")
    raw=bytearray(src.read_bytes())
    for base in (0x3f54,0x6f54):
        prior,stop=rows(raw,base)
        kept=[r for r in prior if r[0] not in (15,29)]
        assert len(kept)+1==len(prior)
        for i,r in enumerate([*kept,stop]):
            struct.pack_into("<II",raw,base+8*i,*r)
    alt=a.out/(name+"-witness")
    alt.write_bytes(raw)
    alt.chmod(0o755)
    after=observe(alt)
    for field in ("section","mapped"):
        assert after[field]==[r for r in entry["source"][field] if r[0] not in (15,29)]
    assert after['worlds']==[127,35] and after['symbol7']==['a'] and after['cli']==''
    entry["witness"]=after
    repeat=a.out/(name+"-repeat")
    repeat.write_bytes(b"sentinel")
    q=subprocess.run([a.editor,"--remove-rpath","--output",repeat,alt],capture_output=True)
    entry["public_repeat"]=dict(status=q.returncode,error=q.stderr.decode().strip(),identical=alt.read_bytes()==repeat.read_bytes())
    record[name]=entry
print(json.dumps(dict(editor=sha(a.editor),cases=record),separators=(",",":")))
