"""Compile actual lazy and eager DSOs and query their linked and loaded DYNAMIC clients."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument("--work",type=Path,required=True)
p.add_argument("--editor",type=Path,required=True)
args=p.parse_args()
work=args.work.resolve()
editor=args.editor.resolve()
work.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,LD_LIBRARY_PATH=str(work))
def run(*cmd):
    return subprocess.run(cmd,cwd=work,env=env,check=True,stdout=subprocess.PIPE,text=True).stdout
def shasum(f): return hashlib.sha256((work/f).read_bytes()).hexdigest()
def get(b,p,n=8):return int.from_bytes(b[p:p+n],"little")
def put(b,p,val):struct.pack_into("<Q",b,p,val)
def inspect(name):
    b=(work/name).read_bytes()
    ph,sh=struct.unpack_from("<QQ",b,32)
    sections=[(p,struct.unpack_from("<IIQQQQIIQQ",b,p)) for p in range(sh,sh+64*get(b,60,2),64)]
    programs=[(p,struct.unpack_from("<IIQQQQQQ",b,p)) for p in range(ph,ph+56*get(b,56,2),56)]
    def string(pool,at):return pool[at:pool.index(0,at)].decode()
    def contents(s):return b[s[4]:s[4]+s[5]]
    sn=contents(sections[get(b,62,2)][1])
    named={string(sn,r[0]):(p,r) for p,r in sections}
    syms={}
    for _,sec in sections:
        if sec[1] in [2,11]:
            strings=contents(sections[sec[6]][1])
            for at in range(sec[4],sec[4]+sec[5],sec[9]):
                syms[string(strings,get(b,at,4))]=(at+8,get(b,at+8))
    def file(va):
        spans=[r[2]+va-r[3] for _,r in programs if r[0]==1 and r[3]<=va and va+8<=r[3]+r[5]]
        assert len(spans)==1
        return spans[0]
    def code(export):
        pc=syms[export][1]; off=file(pc)
        hi,lo=struct.unpack_from("<II",b,off)
        assert hi&0x9f00001f==0x90000000 and lo&0xffc003ff==0xf9400000
        imm=((hi>>29)&3)|(((hi>>5)&0x7ffff)<<2)
        if imm&(1<<20):imm-=1<<21
        return (pc&~4095)+(imm<<12)+((lo>>10)&4095)*8
    dp,ds=named[".dynamic"]; phat,pt=next(item for item in programs if item[1][0]==2)
    rows={get(b,at):get(b,at+8) for at in range(ds[4],ds[4]+ds[5],16)}
    got=named[".got"][1]
    return b,dict(dp=dp,pp=phat,start=ds[3],off=ds[4],got=got[3],gotSize=got[5],
                  pltgot=rows[3],jump=get(b,file(rows[23])),syms=syms,file=file,code=code)

def observe(f):
    rs=[list(map(int,run("./inspect",mode,"./"+f).split())) for mode in ["lazy","now"]]
    assert rs[0]==rs[1] and rs[0][-1]==73
    return rs[0]

for file in ["provider","client","witness"]:
    run("as","-o",file+".o",here/(file+".s"))
run("ld","-shared","--hash-style=sysv","-soname","libval.so","-o","libval.so","provider.o")
run("cc","-O2","-Wall",here/"inspect.c","-ldl","-o","inspect")
script=run("ld","-shared","-z","now","--verbose")
script=re.split("^={5,}$",script,flags=re.M)[1]
old="*(.got.plt) *(.igot.plt) *(.got)"
assert script.count(old)==1
(work/"custom.x").write_text(script.replace(old,"*(.got.plt) *(.igot.plt) QUAD(ADDR(.dynamic)); *(.got)"))
records={}
for mode in ["lazy","now","custom"]:
    linker=["ld","-shared","--hash-style=sysv","-z","now" if mode=="custom" else mode]
    if mode=="custom":linker+=["-T","custom.x"]
    for witnessed in [False,True]:
        prefix="w-" if witnessed else ""
        n=prefix+mode
        run(*linker,"-Map",n+".map","-rpath","$ORIGIN","-o",n+".so","client.o",
            *(["witness.o"] if witnessed else []),"-L.","-lval")
        body,r=inspect(n+".so")
        got=r["syms"]["_GLOBAL_OFFSET_TABLE_"][1]
        m=re.search(r"0x([0-9a-f]+)\s+_GLOBAL_OFFSET_TABLE_",(work/(n+".map")).read_text())
        assert m and int(m[1],16)==got and get(body,r["file"](got))==r["start"]
        summary=dict(source=shasum(n+".so"),start=r["start"],pltgot=r["pltgot"],jump=r["jump"],gotSection=r["got"],
                     designated=got,pltWord=get(body,r["file"](r["pltgot"])),size=r["gotSize"])
        assert summary["pltWord"]==0
        records[n]=summary
        if not witnessed:continue
        assert r["code"]("designated_word")==got
        literal=r["code"]("literal_word")
        seeded=bytearray(body)
        put(seeded,r["file"](literal),r["start"])
        d=r["off"]
        assert get(body,d)==1 and get(body,d+16)==29
        seeded[d:d+32]=body[d+16:d+32]+body[d:d+16]
        original=n+"-input.so"; (work/original).write_bytes(seeded)
        for stripped in [False,True]:
            f=n+("-stripped" if stripped else "-named")+".so"
            if stripped:run("strip","--strip-all","-o",f,original)
            else:(work/f).write_bytes(seeded)
            body,r=inspect(f)
            assert ("_GLOBAL_OFFSET_TABLE_" not in r["syms"])==stripped
            assert r["code"]("designated_word")==got and r["code"]("literal_word")==literal
            start=r["start"]; actual=observe(f)
            assert actual==[start,start,start,73]
            out=f+".public"
            run(editor,"--remove-rpath","--output",out,f)
            assert run(editor,"--print-rpath",out)=="\n"
            public=observe(out); assert public==actual
            record=dict(source=shasum(f),loaded=actual,public=public,publicSHA=shasum(out),variants={})
            for variant in ["headers","plt","section","after-jump","designated","all-equal"]:
                target=bytearray(body)
                for p in [r["dp"]+16,r["dp"]+24,r["pp"]+8,r["pp"]+16,r["pp"]+24]:
                    put(target,p,get(target,p)+16)
                for p in [r["dp"]+32,r["pp"]+32,r["pp"]+40]:
                    put(target,p,get(target,p)-16)
                if "_DYNAMIC" in r["syms"]:put(target,r["syms"]["_DYNAMIC"][0],start+16)
                choices={"headers":[],"plt":[r["pltgot"]],"section":[r["got"]],
                         "after-jump":[r["jump"]+8],"designated":[got],"all-equal":[literal]+
                         [a for a in range(r["got"],r["got"]+r["gotSize"],8) if get(body,r["file"](a))==start]}
                # A cell beyond the last file-backed LOAD has no source write resource.
                try: offsets=[r["file"](a) for a in choices[variant]]
                except AssertionError:
                    record["variants"][variant]="unbacked"
                    continue
                for at in offsets:put(target,at,start+16)
                output=f+"."+variant
                (work/output).write_bytes(target)
                seen=observe(output)
                assert seen[0]==start+16 and (seen[1]==start+16)==(got in choices[variant])
                assert (seen[2]==start+16)==(literal in choices[variant])
                record["variants"][variant]=dict(loaded=seen,updated=choices[variant],sha=shasum(output))
            summary["stripped" if stripped else "unstripped"]=record
report=dict(linker=run("ld","--version").splitlines()[0],libc=run("getconf","GNU_LIBC_VERSION").strip(),
            editor=shasum(editor),records=records)
(work/"result.json").write_text(json.dumps(report,indent=2)+"\n")
