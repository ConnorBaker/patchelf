"""A useful stored set can yield a middle outside the whole-row removal licence."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
ap=argparse.ArgumentParser()
for arg in ("source","exe","project","witness","lake","loader","out"):
    ap.add_argument("--"+arg,type=Path,required=True)
a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=False)
b=a.source.read_bytes()
def u(fmt,x): return struct.unpack_from(fmt,b,x)[0]
ps=range(u("<Q",32),u("<Q",32)+56*u("<H",56),56)
dyn=next(x for x in ps if u("<I",x)==2)
other=next(x for x in ps if u("<I",x)==0x6474e550)
off,addr,size=[u("<Q",dyn+i) for i in [8,16,32]]
slot=next(x for x in range(off,off+size,16) if u("<Q",x)==0)
assert u("<Q",slot+16)==0
protected=slot+24
def run(args,cwd=None):return subprocess.run(args,cwd=cwd,capture_output=True,text=True,timeout=40)
res=[]
for value in [0,37]:
    c=bytearray(b)
    struct.pack_into("<IIQQQQQQ",c,other,0x6ffea000,4,protected,addr+protected-off,addr+protected-off,8,8,1)
    struct.pack_into("<Q",c,protected,value)
    s=a.out/("source"+str(value));s.write_bytes(c)
    w=run([a.lake,"env","lean","--run",a.witness,s,"libc.so.6"],a.project)
    assert w.returncode==0,(w.stdout,w.stderr)
    m=a.out/("middle"+str(value));written=run([a.exe,"--set-rpath","libc.so.6","--output",m,s]);assert written.returncode==0,written
    middle=m.read_bytes()
    assert middle[protected:protected+8]==c[protected:protected+8]
    target=a.out/("output"+str(value));target.write_bytes(b"retained")
    removed=run([a.exe,"--remove-rpath","--output",target,m])
    assert (removed.returncode==0)==(value==0),(value,removed)
    assert removed.returncode==0 or target.read_bytes()==b"retained"
    # Independent different realization, using that the sole path is trailing.
    alternative=a.out/("tag-only"+str(value));z=bytearray(middle);struct.pack_into("<Q",z,slot,0);alternative.write_bytes(z)
    assert z[protected:protected+8]==c[protected:protected+8]
    observe=run([a.lake,"env","lean","--run",Path(__file__).resolve().parent/"Current.lean",m,alternative],a.project)
    assert observe.returncode==0,(observe.stdout,observe.stderr)
    native=[]
    for path in [s,m,alternative]:
        r=run([a.loader,path,"--version"]);assert r.returncode==0,(path,r.stderr)
        native.append(r.stdout.strip())
    assert s.read_bytes()==c and m.read_bytes()==middle
    res.append(dict(protectedValue=value,originalWitness=w.stdout.splitlines()[-1],
        source=hashlib.sha256(c).hexdigest(),middle=hashlib.sha256(middle).hexdigest(),removal=removed.returncode,
        error=removed.stderr.strip(),destination=hashlib.sha256(target.read_bytes()).hexdigest(),
        feasibleAlternative=hashlib.sha256(z).hexdigest(),fresh=observe.stdout.splitlines()[-1],native=native))
(a.out/"results.json").write_text(json.dumps(res,indent=2)+"\n")
