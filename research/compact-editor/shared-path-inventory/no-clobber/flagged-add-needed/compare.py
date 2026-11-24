"""Usage: compare.py REPO UPSTREAM BASE CANDIDATE. Tests the flag at its real phase boundary."""
from pathlib import Path
import os
import shutil
import struct
import subprocess
import sys
import tempfile
r,reference,selected,candidate=map(lambda s: Path(s).resolve(),sys.argv[1:])
sys.dont_write_bytecode=True
sys.path.insert(0,str(r/"editor/tests"))
from comparison import sections, library
from named_paths import independent_pool
env={k:v for k,v in os.environ.items() if k not in ("LD_LIBRARY_PATH","LD_PRELOAD","PATCHELF_DEBUG")}
env["LC_ALL"]="C"

def call(t,*args): return subprocess.run([t,*args],capture_output=True,env=env)
def ok(t,*args):
    q=call(t,*args)
    assert (q.returncode,q.stderr)==(0,b""),(args,q)
    return q.stdout
def frame(file):
    b=file.read_bytes()
    ss=sections(b)[2]; dyn=next(s for s in ss if s[1]==6); st=ss[dyn[6]]
    return [(s[4],b[s[4]:s[4]+s[5]]) for s in (dyn,st)]
def getval(file):
    return int(ok(sys.executable,"-c","import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).observe())",file))
flag="--no-clobber-old-sections"
a="liboverride.so"
b="libbase.so"
old="libdrop.so"
query=("--print-needed","--print-rpath")
def view(file): return ok(reference,"--print-needed",file).decode().splitlines()

def check(w):
    for sub,base,extra in [("old",17,61),("new",23,73)]:
        lib=w/sub;lib.mkdir()
        for n,body in [(b,f"int choose(void){{return {base};}}"),(a,f"int choose(void){{return {extra};}}"),(old,"int discardable(void){return 0;}")]:
            library(lib/n,body,"-Wl,-soname,"+n)
    for spare in (0,4):
      for resident in (False,True):
        src=w/"source.so"
        body="extern int choose(void); int observe(void){return choose();}"
        if resident: body+=' int store __asm__("liboverride.so") = 2;'
        library(src,body,f"-Wl,--spare-dynamic-tags={spare}", "-Wl,-rpath,$ORIGIN/old","-Wl,--no-as-needed","-L"+str(w/"old"),"-l:libbase.so","-l:libdrop.so")
        areas=frame(src); rows=list(struct.iter_unpack("<QQ",areas[0][1]))
        assert len(rows)-next(i for i,row in enumerate(rows) if not row[0])-1==spare
        assert (a.encode()+b"\0" in areas[1][1])==resident and getval(src)==17 and view(src)==[b,old]
        before=src.read_bytes()
        oldplain=w/"bare-old"; newplain=w/"bare-new"
        assert ok(selected,"--add-needed",a,"--output",oldplain,src)==b""
        assert ok(candidate,"--add-needed",a,"--output",newplain,src)==b""
        assert oldplain.read_bytes()==newplain.read_bytes() and getval(newplain)==61
        for prior in ([],["--set-rpath","$ORIGIN/new"],["--remove-needed",old]):
          for tool in [reference,selected,candidate]:
            stage=w/"phase.so"
            if prior:
                ok(tool,flag,*prior,"--output",stage,src)
            else: shutil.copyfile(src,stage)
            prior_needed=view(stage)
            phased=frame(stage)
            output=w/"edited.so"
            values=[]
            for printflags in ((),query):
                output.write_bytes(b"sentinel")
                cmd=[flag,*printflags,*prior,"--add-needed",a,"--output",output,src]
                res=call(tool,*cmd)
                expected=b"$ORIGIN/old\nlibbase.so\nlibdrop.so\n" if printflags else b""
                assert res.stdout==expected and src.read_bytes()==before
                if tool==selected:
                    assert res.returncode==1 and output.read_bytes()==b"sentinel",res
                    continue
                assert (res.returncode,res.stderr)==(0,b""),res
                data=output.read_bytes()
                assert view(output)==[a,*prior_needed], (cmd,view(output))
                path=ok(tool,"--print-rpath",output).rstrip()
                assert path==(b"$ORIGIN/new" if "--set-rpath" in prior else b"$ORIGIN/old")
                assert getval(output)==(73 if "--set-rpath" in prior else 61)
                values.append(data)
            if tool==selected: continue
            assert values[0]==values[1]
            expected_reads=[data[pos:pos+len(buf)]==buf for pos,buf in phased]
            assert expected_reads==[True,True],(tool.name,prior,expected_reads)
            if not prior and resident and spare==4:
                # The original pool must stay retired across a later SET in either flag mode.
                later=w/"later.so"
                for nextflags in ([],[flag]):
                    ok(tool,*nextflags,"--set-rpath","$ORIGIN/new","--output",later,output)
                    pos,buf=phased[1]
                    same = later.read_bytes()[pos:pos+len(buf)] == buf
                    assert same and getval(later)==73
                    print("separate next SET",tool.name,nextflags,"original pool still equal",same,"provider",getval(later))
            print("ADD",spare,resident,prior[:1],tool.name,"old→new origins",[p for p,_ in phased],[p for p,_ in frame(output)],
                  "fixed phases",expected_reads,"NEEDED",view(output),"provider",getval(output))
    # Cache removal belongs to this phase and still preserves the two original windows.
    cachebase=w/"cache-base.so"
    library(cachebase,body,"-Wl,--build-id=sha1", "-Wl,-rpath,$ORIGIN/old","-Wl,--no-as-needed",
            "-L"+str(w/"old"),"-l:libbase.so","-l:libdrop.so")
    for tool in (reference,candidate):
        cached=w/"cached.so"; out=w/"cache-edited.so"
        ok(tool,"--build-resolution-cache","--output",cached,cachebase)
        assert b".note.nixos.ldcache" in ok("readelf","-SW",cached)
        oldareas=frame(cached)
        ok(tool,flag,"--add-needed",a,"--output",out,cached)
        assert b".note.nixos.ldcache" not in ok("readelf","-SW",out)
        assert all(out.read_bytes()[p:p+len(raw)]==raw for p,raw in oldareas)
        assert getval(out)==61
        print("cached ADD",tool.name,"absent final cache, both windows held, provider",getval(out))
    for future in (a,"libcontrary.so"):
        twin=w/"split.so"
        pool=frame(cachebase)[1][1]
        twin.write_bytes(independent_pool(cachebase.read_bytes(),pool+future.encode()+b"\0",sections))
        assert getval(twin)==17
        for tool in (reference,candidate):
            out=w/"split-edited.so"; out.write_bytes(b"sentinel")
            result=call(tool,flag,"--print-needed","--add-needed",a,"--output",out,twin)
            assert result.stdout == b"libbase.so\nlibdrop.so\n"
            if result.returncode:
                assert out.read_bytes()==b"sentinel"
                names=[]; guest=None
            else:
                names=view(out)
                guest=getval(out)
            assert (result.returncode == 0) == (tool == reference or future == a)
            if not result.returncode: assert names==[a,b,old] and guest==61
            print("split",future,tool.name,result.returncode,names,guest,result.stderr.decode().strip() or "ok")
        if future != a:
            for tool in (reference,selected,candidate):
                for later in ([],["--add-debug-tag"],["--build-resolution-cache"]):
                    out=w/"order.so";out.write_bytes(b"sentinel")
                    result=call(tool,flag,"--print-needed","--add-needed",a,*later,"--output",out,twin)
                    assert result.stdout==b"libbase.so\nlibdrop.so\n"
                    if tool == reference:
                        assert (result.returncode,result.stderr)==(0,b"")
                        assert view(out)==[a,b,old] and getval(out)==61
                    else:
                        message = "unsupported changed operation with --no-clobber-old-sections"
                        if later == ["--build-resolution-cache"]: message = "resolution cache string owners differ"
                        elif tool == candidate: message = "read-only startup slot" if later else "emitted named NEEDED differs"
                        assert result.returncode==1 and result.stderr==("patchelf: " + message + "\n").encode()
                        assert out.read_bytes()==b"sentinel"
                    print("two faults",tool.name,later,result.returncode,result.stderr.decode().strip() or "ok")
    # Repeated requests deduplicate; a name already in the input is still prepended.
    moved=w/"moved-package"; moved.mkdir()
    for tool in (reference,candidate):
        out=moved/tool.name
        assert ok(tool,flag,"--print-needed","--add-needed",b,"--add-needed",a,"--add-needed",b,
                  "--output",out,src)==b"libbase.so\nlibdrop.so\n"
        assert view(out)==[b,a,b,old]
    for sub in ("old","new"): shutil.move(w/sub,moved/sub)
    for tool in (reference,candidate):
        assert getval(moved/tool.name)==17
    (moved/"old"/a).unlink()
    for tool in (reference,candidate):
        e=call(sys.executable,"-c","import ctypes,sys;ctypes.CDLL(sys.argv[1])",moved/tool.name)
        assert e.returncode and a.encode() in e.stderr
        print("relocated argv repeats",tool.name,[b,a,b,old],"provider 17; missing requested DSO after withdrawal")
with tempfile.TemporaryDirectory(prefix="patchelf-kept-needed-check-") as t: check(Path(t))
