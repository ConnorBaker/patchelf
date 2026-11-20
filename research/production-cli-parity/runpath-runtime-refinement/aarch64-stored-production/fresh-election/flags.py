"""Find original-source set successes that the additional file publication checks refuse."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
p=argparse.ArgumentParser()
for key in ("input","lake","project","exe","loader","out"):
    p.add_argument("--"+key,type=Path,required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
b=a.input.read_bytes()
def u(fmt,off): return struct.unpack_from(fmt,b,off)[0]
base=u("<Q",40)
ss=u("<Q",base+64*u("<H",62)+24)
rows={b[ss+u("<I",k):b.index(0,ss+u("<I",k))].decode():k for k in range(base,base+64*u("<H",60),64)}
stack=next(k for k in range(u("<Q",32),u("<Q",32)+56*u("<H",56),56) if u("<I",k)==0x6474e551)
results={}
for label in ["duplicate-interp","duplicate-text","empty-incongruent-load"]:
    c=bytearray(b)
    if label=="empty-incongruent-load":
        assert u("<Q",stack+32)==u("<Q",stack+40)==0
        for fmt,off,val in [("<I",stack,1),("<Q",stack+8,1),("<Q",stack+48,4096)]:
            struct.pack_into(fmt,c,off,val)
    else:
        other=".interp" if label=="duplicate-interp" else ".text"
        struct.pack_into("<I",c,rows[".plt"],u("<I",rows[other]))
    s=a.out/label
    s.write_bytes(c)
    def call(args,cwd=None):
        return subprocess.run(args,cwd=cwd,capture_output=True,text=True,timeout=40)
    w=call([a.lake,"env","lean","--run",here/"Original.lean",s,"libc.so.6"],a.project)
    assert w.returncode==0,w
    g=call([a.lake,"env","lean","--run",here/"FlagGates.lean",s],a.project)
    assert g.returncode==0,g
    out=a.out/(label+"-out")
    out.write_bytes(b"unchanged")
    publication=call([a.exe,"--set-rpath","libc.so.6","--output",out,s])
    native=call([a.loader,s,"--version"])
    assert (publication.returncode==0)==(label=="duplicate-text")
    assert publication.returncode==0 or out.read_bytes()==b"unchanged"
    assert (native.returncode==0)==(label!="empty-incongruent-load")
    assert s.read_bytes()==c
    results[label]=dict(source=hashlib.sha256(c).hexdigest(),sourceWitness=w.stdout.splitlines()[-1],
        sourceAndPureValidation=g.stdout.splitlines(),publication=publication.returncode,error=publication.stderr.strip(),
        native=native.returncode,app=native.stdout.strip(),destination=hashlib.sha256(out.read_bytes()).hexdigest())
(a.out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
