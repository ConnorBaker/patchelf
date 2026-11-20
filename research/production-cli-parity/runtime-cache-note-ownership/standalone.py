"""Exercise once-only cache building against actual mapped notes and two store providers."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ["cli","world","loader","libc-dir","provider-b"]:
    parser.add_argument("--"+arg, required=True, type=Path)
parser.add_argument("--fixed", action="store_true")
a = parser.parse_args()
sha = lambda b: hashlib.sha256(b).hexdigest()

def records(b):
    """Read these fixtures' mapped ELF64LE Nix notes independently of section names."""
    get = lambda fmt, off: struct.unpack_from("<"+fmt,b,off)[0]
    base, stride, count = get("Q",32), get("H",54), get("H",56)
    ph = [struct.unpack_from("<IIQQQQQQ",b,base+i*stride) for i in range(count)]
    out = []
    for kind,_,_,addr,_,_,memsz,align in ph:
        if kind != 4: continue
        maps = [p[2]+addr-p[3] for p in ph if p[0]==1 and p[3]<=addr and addr+memsz<=p[3]+p[5]]
        assert len(maps)==1
        pos=maps[0]; end=pos+memsz; align=8 if align==8 else 4
        while pos+12<=end:
            n,d,t=struct.unpack_from("<III",b,pos)
            start=pos+((12+n+align-1)//align)*align
            if t==0x63a86cb6 and b[pos+12:pos+12+n]==b"NixOS\0":
                assert start+d<=end
                out.append(sha(b[start:start+d]))
            pos=start+((d+align-1)//align)*align
    return out

src=(a.world/"cached").read_bytes()
hidden=(a.world/"hidden").read_bytes()
plain=(a.world/"original").read_bytes()
one=records(src)
assert len(one)==1 and records(hidden)==one and not records(plain)
path=subprocess.check_output(["readelf","-Wd",a.world/"cached"]).decode()
old=next(x.split("[")[1].split("]")[0] for x in path.splitlines() if "(RUNPATH)" in x).encode()
new=bytes(a.provider_b); assert len(new)==len(old)
def stale(b):
    assert b.count(old+b"\0")==1
    return b.replace(old+b"\0",new+b"\0")
samples={"fresh":plain,"canonical":src,"hidden":hidden,"canonical-stale":stale(src),
         "hidden-stale":stale(hidden),"two-notes":(a.world/"rebuild-hidden-C").read_bytes()}
assert len(records(samples["two-notes"]))==2
rows={}
with tempfile.TemporaryDirectory(prefix="standalone-loader-") as tmp:
    top=Path(tmp)
    for label,b in samples.items():
        case=top/label;case.mkdir();shutil.copy2(a.world/"app",case/"app")
        srcfile=case/"source";srcfile.write_bytes(b); dst=case/"librequest.so";dst.write_bytes(b"SENTINEL")
        r=subprocess.run([a.cli,"--build-resolution-cache","--output",dst,srcfile],capture_output=True)
        after=dst.read_bytes()
        row={"input":sha(b),"before_notes":records(b),"status":r.returncode,"stderr":r.stderr.decode().strip()}
        if r.returncode:
            assert after==b"SENTINEL"
            row["destination_preserved"]=True
        else:
            run=subprocess.run([a.loader,"--inhibit-cache","--library-path",a.libc_dir,case/"app"],capture_output=True)
            assert run.returncode==0 and run.stdout.splitlines()[0] in (b"35", b"37") and old + b"/" in run.stdout, (label,run.stderr,run.stdout)
            row.update(output=sha(after),same=(after==b),after_notes=records(after),provider=run.stdout.decode().splitlines())
        assert srcfile.read_bytes()==b
        if a.fixed:
            if label in ("fresh","canonical","hidden"):
                assert r.returncode==0 and records(after)==one and (label=="fresh" or after==b), (label,row)
            else: assert r.returncode!=0,(label,row)
        rows[label]=row
print(json.dumps({"cli":sha(a.cli.read_bytes()),"app":sha((a.world/"app").read_bytes()),"loader":sha(a.loader.read_bytes()),"rows":rows},indent=2))
