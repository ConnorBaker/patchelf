"""Compare preservation of a current observation with equality of an unused NULL value."""
import argparse
from pathlib import Path
import struct
import subprocess
import json
import hashlib
p=argparse.ArgumentParser()
for k in ("input","exe","lake","project","loader","witness","out"):p.add_argument("--"+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False);b=a.input.read_bytes();here=Path(__file__).resolve().parent
def at(fmt,x):return struct.unpack_from(fmt,b,x)[0]
ph=list(range(at("<Q",32),at("<Q",32)+56*at("<H",56),56))
d=next(k for k in ph if at("<I",k)==2);p=next(k for k in ph if at("<I",k)==0x6474e550)
off,va,size=[at("<Q",d+k) for k in [8,16,32]]
slot=next(k for k in range(off,off+size,16) if at("<Q",k)==0)
def run(args,cwd=None):return subprocess.run(args,cwd=cwd,capture_output=True,text=True,timeout=45)
def sha(data):return hashlib.sha256(data).hexdigest()
result=[]
for old,residual,width in [(0,37,8),(1508,37,24),(1508,1508,24)]:
    out=a.out/f"{old}-{residual}-{width}";out.mkdir()
    c=bytearray(b);start=slot+32-width
    struct.pack_into("<IIQQQQQQ",c,p,0x6ffea000,4,start,va+start-off,va+start-off,width,width,1)
    struct.pack_into("<Q",c,slot+8,old);struct.pack_into("<Q",c,slot+24,residual)
    source=out/"source";source.write_bytes(c)
    w=run([a.lake,"env","lean","--run",a.witness,source,"libc.so.6"],a.project)
    assert w.returncode==0,(w.stdout,w.stderr)
    middle=out/"middle";edited=run([a.exe,"--set-rpath","libc.so.6","--output",middle,source]);assert edited.returncode==0
    m=middle.read_bytes();assert c[start:start+width]==m[start:start+width]
    check={"oldNullValue":old,"currentTerminatorValue":residual,"observedOffset":start,"observedSize":width,
        "originalSource":sha(c),"middle":sha(m),"witness":w.stdout.splitlines()[-1]}
    dest=out/"official-remove";dest.write_bytes(b"sentinel")
    removal=run([a.exe,"--remove-rpath","--output",dest,middle])
    check["actualStatus"]=removal.returncode
    assert not removal.returncode or dest.read_bytes()==b"sentinel"
    for policy in ["tag-only","copy-record"]:
        data=bytearray(m)
        if policy=="tag-only":struct.pack_into("<Q",data,slot,0)
        else:data[slot:slot+16]=m[slot+16:slot+32]
        f=out/policy;f.write_bytes(data)
        r=run([a.loader,f,"--version"]);assert r.returncode==0 and r.stdout.startswith("apt ")
        ob=run([a.lake,"env","lean","--run",here/"Current.lean",middle,f],a.project);assert ob.returncode==0,(ob.stdout,ob.stderr)
        protected=data[start:start+width]==m[start:start+width]
        assert protected==(policy=="tag-only" or width==8 or old==residual)
        check[policy]=dict(file=sha(data),preservesOpaque=protected,activeMeaning=ob.stdout.splitlines()[-1],
                           native=r.stdout.strip(),firstNullValue=struct.unpack_from("<Q",data,slot+8)[0])
    result.append(check)
(a.out/"results.json").write_text(json.dumps(result,indent=2)+"\n")
