"""Replay actual reached print/remove, independent SHT/PT selection and an opaque payload conflict."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("editor", "originals", "positions", "world", "out"):
    p.add_argument("--" + name, type=Path, required=True)
p.add_argument("--expect-joined", action="store_true")
a = p.parse_args()
a.out.mkdir()
ENV = {"PATH": os.defpath, "LC_ALL": "C"}
def run(args):
    proc = subprocess.run(args, cwd=a.world, env=ENV, capture_output=True, timeout=45)
    return [proc.returncode, proc.stdout.decode(errors="replace"), proc.stderr.decode(errors="replace")]
def u16(b, i): return struct.unpack_from("<H",b,i)[0]
def u32(b, i): return struct.unpack_from("<I",b,i)[0]
def u64(b, i): return struct.unpack_from("<Q",b,i)[0]
def phdrs(b):
    return [u64(b,32)+i*u16(b,54) for i in range(u16(b,56))]
def shdrs(b):
    return [u64(b,40)+i*u16(b,58) for i in range(u16(b,60))]
def digest(b): return hashlib.sha256(b).hexdigest()
def rows(b, start, size):
    out=[]
    for i in range(size//16):
        k,v=struct.unpack_from("<QQ",b,start+16*i)
        if k==0: return out
        out.append((k,v))
    raise ValueError("missing terminator")
def observe(b):
    ph,sh=phdrs(b),shdrs(b)
    prog,= [p for p in ph if u32(b,p)==2]
    sec,= [s for s in sh if u32(b,s+4)==6]
    runtime=rows(b,u64(b,prog+8),u64(b,prog+32))
    declared=rows(b,u64(b,sec+24),u64(b,sec+32))
    osPayloads=[(u32(b,p),digest(b[u64(b,p+8):u64(b,p+8)+u64(b,p+32)]))
        for p in ph if 0x60000000<=u32(b,p)<=0x6fffffff and u32(b,p) not in (0x6474e551,0x6474e552)]
    pool=sh[u32(b,sec+40)]
    linked=b[u64(b,pool+24):u64(b,pool+24)+u64(b,pool+32)]
    addr,=[v for k,v in runtime if k==5]; size,=[v for k,v in runtime if k==10]
    back,=[u64(b,p+8)+addr-u64(b,p+16) for p in ph if u32(b,p)==1 and u64(b,p+16)<=addr and addr+size<=u64(b,p+16)+u64(b,p+32)]
    return runtime,declared,osPayloads,digest(linked),digest(b[back:back+size])
def native(path):return run([path,"--version"])
def pub(case,path,opts):
    mid=a.out/(case+"-"+opts[0].removeprefix("--"))
    mid.write_bytes(b"sentinel");mid.chmod(0o755)
    original=path.read_bytes();obs=observe(original)
    cmd=run([a.editor,*opts,"--output",mid,path]); assert path.read_bytes()==original
    result={"command":cmd,"source":digest(original),"sourceNative":native(path)}
    if cmd[0]:
        assert mid.read_bytes()==b"sentinel"
        return result
    raw=mid.read_bytes(); actual=observe(raw)
    result.update(sha=digest(raw),native=native(mid),diff=[i for i,(x,y) in enumerate(zip(original,raw)) if x!=y],
        sameOS=actual[2]==obs[2],samePools=actual[3:]==obs[3:],effect=all(y==[r for r in x if r[0] not in (15,29)] for x,y in zip(obs[:2],actual[:2])))
    repeat=mid.with_suffix(".again")
    result["repeat"]=run([a.editor,"--remove-rpath","--output",repeat,mid])
    result["identity"]=repeat.exists() and repeat.read_bytes()==raw
    return result
names=["program-partial","section-partial","dyn-link","sym-link","both-links","sym-addr","dyn-addr","pool-restored-sym-link","pool-restored-dyn-link","pool-restored-sym-addr"]
sources={n:a.originals/("1540-output-"+n)/"source" for n in names}
for n in ("trailing","two-trailing","interposed"): sources[n]=a.positions/n
base=sources["sym-link"].read_bytes()
for delta in [0,1,7,8]:
    b=bytearray(base)
    p,=[p for p in phdrs(b) if u32(b,p)==0x6ffea000]
    struct.pack_into("<Q",b,p+8,64976+delta)
    struct.pack_into("<Q",b,p+32,1)
    f=a.out/("tag-byte-"+str(delta))
    f.write_bytes(b);f.chmod(0o755);sources[f.name]=f
result={n:dict(standalone=pub(n,f,["--remove-rpath"]),mixed=pub(n,f,["--print-rpath","--remove-rpath"])) for n,f in sources.items()}
if a.expect_joined:
    for case, actions in result.items():
        for action, check in actions.items():
            refusal = case == "tag-byte-0" or (case == "program-partial" and action == "mixed")
            assert (check["command"][0] != 0) == refusal, (case,action,check)
            if refusal: continue
            assert all(check[k] for k in ["identity","sameOS","samePools","effect"]), (case,action,check)
            assert check["sourceNative"][1].startswith("apt 9.7.6") and check["native"][1].startswith("apt 2.8.4")
            if action == "mixed": assert check["command"][1] == "GLIBCXX_3.4.32\n"
print(json.dumps(result,indent=2))
