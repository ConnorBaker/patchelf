"""Read both ELF views of version-owner substitution and exercise the native loader."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser()
for name in ["official", "lean", "sdk", "imports", "out"]:
    p.add_argument("--" + name, type=Path)
p.add_argument("--fixtures-only", action="store_true")
p.add_argument("--inspect", type=Path, metavar="ELF")
p.add_argument("--cc", default="cc")
p.add_argument("--objcopy", default="objcopy")
a = p.parse_args()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
env = {k: v for k, v in os.environ.items() if k in ("HOME", "PATH", "TMPDIR", "LANG", "LC_ALL")}


def command(*argv, ok=True, extra=None):
    r = subprocess.run(list(map(str, argv)), cwd=work, env=env | (extra or {}), capture_output=True, text=True)
    if ok and r.returncode:
        raise RuntimeError((list(map(str, argv)), r.returncode, r.stderr))
    return r


def inspect(b):
    assert b[:6] == b"\x7fELF\x02\x01"
    sections = [struct.unpack_from("<IIQQQQIIQQ", b, u64(b,40)+i*u16(b,58)) for i in range(u16(b,60))]
    segments = [struct.unpack_from("<IIQQQQQQ", b,u64(b,32)+i*u16(b,54)) for i in range(u16(b,56))]
    dynseg, = [s for s in segments if s[0]==2]
    needsec, = [s for s in sections if s[1]==0x6ffffffe]
    def mapped(address, size):
        offsets = [s[2]+address-s[3] for s in segments if s[0]==1 and s[3]<=address and address+size<=s[3]+s[5]]
        assert len(offsets)==1, offsets
        return offsets[0]
    rows = []
    for i in range(dynseg[2],dynseg[2]+dynseg[5],16):
        tag, val=struct.unpack_from("<QQ",b,i)
        if tag==0: break
        rows.append((tag,val,i))
    def unique(tag):
        value, = [v for t,v,_ in rows if tag==t]
        return value
    def name(pool, i):
        end=pool.find(b"\0",i)
        return pool[i:end].decode() if i<len(pool) and end!=-1 else None
    dynsize=unique(10); pooloff=mapped(unique(5),dynsize); pool=b[pooloff:pooloff+dynsize]
    link=sections[needsec[6]]
    section_pool=b[link[4]:link[4]+link[5]]
    def versions(start,pool,limit):
        out=[]
        for _ in range(limit):
            rev,count,idx,aux,nxt=struct.unpack_from("<HHIII",b,start)
            vals=[]; at=start+aux
            for j in range(count):
                hashed,flags,other,n,an=struct.unpack_from("<IHHII",b,at)
                vals.append([name(pool,n),hashed,flags,other])
                at+=an
            out.append(dict(filename=name(pool,idx),revision=rev,aux=vals,index=idx))
            if not nxt: return out
            assert nxt >= 16 and start+nxt+16 <= len(b)
            start+=nxt
        raise ValueError("no version chain terminator in bound")
    attrs=dict(needed=[name(pool,v) for t,v,_ in rows if t==1], runtime=versions(mapped(unique(0x6ffffffe),16),pool,len(b)//16),
               section=versions(needsec[4],section_pool,needsec[7]),dynamicCount=unique(0x6fffffff),poolSize=dynsize,linkedSize=link[5],
               unknown=[v for t,v,_ in rows if t==0x6fffed00])
    return attrs,rows,sections,pool


def u16(b,p): return struct.unpack_from("<H",b,p)[0]
def u64(b,p): return struct.unpack_from("<Q",b,p)[0]


if a.inspect:
    print(json.dumps(inspect(a.inspect.read_bytes())[0]))
    raise SystemExit(0)
if not a.out or not a.fixtures_only and not all([a.official, a.lean, a.sdk, a.imports]):
    p.error("supply --out with --fixtures-only or all five paths for the historical comparison")
a.out.mkdir(parents=True, exist_ok=True)
work = Path(tempfile.mkdtemp(prefix="needed owner ", dir=a.out.resolve()))


def provider(directory,symbol,filename):
    path=work/directory; path.mkdir(exist_ok=True)
    src=work/(symbol+".c"); src.write_text("int "+symbol+"(void){return "+str(37 if symbol=="alpha" else 5)+";}\n")
    version=work/(symbol+".map"); version.write_text(f"V_{symbol} {{ global: {symbol}; local: *; }};\n")
    command(a.cc,"-shared","-fPIC","-Wl,--build-id=none",f"-Wl,--version-script={version},-soname,{filename}",src,"-o",path/filename)


for directory, names in [("original",["libalpha.so","libbeta.so"]),("exchanged",["libbeta.so","libalpha.so"]),("suffix",["alpha.so","libbeta.so"])]:
    for symbol,name in zip(["alpha","beta"],names):
        provider(directory,symbol,name)
main=work/"main.c";main.write_text('extern int alpha(void),beta(void);int main(void){return alpha()+beta()==42?0:1;}\n')
source=work/"original-consumer"
command(a.cc,"-Wl,--build-id=none",main,"-L"+str(work/"original"),"-lalpha","-lbeta","-o",source)
def native(file, libs):
    r=command(file,ok=False,extra={"LD_LIBRARY_PATH":str(work/libs),"LD_BIND_NOW":"1"})
    return {"exit":r.returncode,"stderr":r.stderr.replace(str(work),"$WORK")}
assert native(source,"original")["exit"]==0
original=source.read_bytes(); view,rows,sections,pool=inspect(original)
split=work/"split-consumer"; poolfile=work/"pool";poolfile.write_bytes(pool)
command(a.objcopy,"--add-section",f".version_strings={poolfile}",source,split)
data=bytearray(split.read_bytes()); _,_,shs,_=inspect(data)
shstr=shs[u16(data,62)]; shnames=data[shstr[4]:shstr[4]+shstr[5]]
other,= [i for i,s in enumerate(shs) if shnames[s[0]:].split(b"\0",1)[0]==b".version_strings"]
need, = [i for i,s in enumerate(shs) if s[1]==0x6ffffffe]
shbase=u64(data,40); stride=u16(data,58)
struct.pack_into("<I",data,shbase+stride*other+4,3)
struct.pack_into("<I",data,shbase+stride*need+40,other)
split.write_bytes(data)
assert inspect(data)[0]["runtime"]==inspect(data)[0]["section"] and native(split,"original")["exit"]==0

divergent=work/"divergent-consumer"
different=bytearray(data)
sh=shs[other]; start,end=sh[4],sh[4]+sh[5]
old_text=bytes(different[start:end])
assert old_text.count(b"libalpha.so") == 1
different[start:end]=old_text.replace(b"libalpha.so",b"libzebra.so")
divergent.write_bytes(different); divergent.chmod(0o755)
assert native(divergent,"original")["exit"]==0
if a.fixtures_only:
    print(work)
    raise SystemExit(0)

def mutate_debug(label, tag):
    out=work/label; raw=bytearray(original)
    debug,=[pos for t,v,pos in rows if t==21]
    old,=[v for t,v,pos in rows if t==1 and pool[v:].split(b"\0",1)[0]==b"libalpha.so"]
    struct.pack_into("<QQ",raw,debug,tag,old)
    out.write_bytes(raw)
    return out

zero=work/"zero-count-consumer"; z=bytearray(original)
word,=[pos for t,v,pos in rows if t==0x6fffffff]
struct.pack_into("<Q",z,word+8,0); zero.write_bytes(z);zero.chmod(0o755)
assert native(zero,"original")["exit"]==0
dup=mutate_debug("repeated-needed",1)
unknown=mutate_debug("opaque-tag",0x6fffed00)
swap=[("libalpha.so","libbeta.so"),("libbeta.so","libalpha.so")]
cases=[("swap",source,swap),("chain",source,[("libalpha.so","libbeta.so"),("libbeta.so","libgamma.so")]),
       ("repeat-key",source,[("libalpha.so","discarded.so"),*swap]),("duplicate-occurrence",dup,swap),
       ("unknown",unknown,swap),("split-suffix",split,[("libalpha.so","alpha.so")]),
       ("split-different",divergent,[("libalpha.so","alpha.so"),("libzebra.so","zebra.so")]),
       ("zero-count",zero,swap)]
records=[]
for label,src,pairs in cases:
    old_hash=sha(src); old=inspect(src.read_bytes())[0]; change=dict(pairs)
    for impl,exe in [("production",a.lean.resolve()),("upstream",a.official.resolve()),("stored",a.sdk.resolve())]:
        out=work/(label+"-"+impl);args=[v for pair in pairs for v in ("--replace-needed",*pair)]
        if impl=="stored":
            out.write_bytes(b"sentinel")
            r=command(exe,"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",
                Path(__file__).resolve().with_name("StoredNeededMain.lean"),src,out,
                *(arg for pair in pairs for arg in pair),ok=False,extra={"LEAN_PATH":str(a.imports.resolve())})
            if label in ("chain","zero-count"):
                error="no common stored index" if label=="chain" else "inconsistent version need extent"
                assert r.returncode and error in r.stderr and out.read_bytes()==b"sentinel"
                records.append(dict(case=label,implementation=impl,request=pairs,source_sha256=old_hash,
                                    refused=r.stderr.strip(),sentinel_unchanged=True))
                continue
            assert r.returncode==0,(r.stdout,r.stderr)
        else:
            command(exe,*args,"--output",out,src)
        fresh=inspect(out.read_bytes())[0]
        assert sha(src)==old_hash and fresh["needed"]==[change.get(n,n) for n in old["needed"]]
        def meaning(v):return [(r["filename"],r["revision"],r["aux"]) for r in v]
        def wanted(v):return [(change.get(n,n),r,aux) for n,r,aux in meaning(v)]
        assert (meaning(fresh["section"])==wanted(old["section"])) == (label!="zero-count")
        assert fresh["unknown"]==old["unknown"]
        runtime_ok=meaning(fresh["runtime"])==wanted(old["runtime"])
        result=dict(case=label,implementation=impl,request=pairs,source_sha256=old_hash,output_sha256=sha(out),
                    source=old,emitted=fresh,runtime_matches=runtime_ok)
        if label=="zero-count":
            assert not runtime_ok and meaning(fresh["runtime"])==meaning(old["runtime"])
        elif label.startswith("split-") and impl!="stored":
            assert not runtime_ok and any(v["filename"] is None for v in fresh["runtime"])
        else:
            assert runtime_ok
        if label in ("swap","repeat-key"):
            out.chmod(0o755)
            result["original_world"]=native(out,"original")
            result["exchanged_world"]=native(out,"exchanged")
            assert result["original_world"]["exit"]!=0 and "not found" in result["original_world"]["stderr"]
            assert result["exchanged_world"]["exit"]==0, result
        if label.startswith("split-") and impl=="stored":
            out.chmod(0o755)
            result["suffix_world"]=native(out,"suffix")
            assert result["suffix_world"]["exit"]==0
        records.append(result)
receipt=work/"receipt.json"
receipt.write_text(json.dumps(dict(executables={"production":sha(a.lean),"upstream":sha(a.official)},
    compiler=command(a.cc,"--version").stdout.splitlines()[0],source_native=native(source,"original"),
    split_native=native(split,"original"),divergent_native=native(divergent,"original"),zero_count_native=native(zero,"original"),cases=records),indent=2)+"\n")
print(receipt)
