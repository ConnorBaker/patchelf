"""Run the real named path and guest before and after each public command."""
from pathlib import Path
import json
import hashlib
import os
import shutil
import sys
import struct
import subprocess

work = Path.cwd()
sys.path.insert(0, str(work / "editor/tests"))
from comparison import ENV, dynamic, library, run, sections
from named_paths import independent_pool

old, new, empty = "$ORIGIN/A", "$ORIGIN/B", "$ORIGIN/unneeded"
lib = "libevents.so.1"
for directory, value in (("A",31),("B",79)):
    (work/directory).mkdir(exist_ok=True)
    library(work/directory/lib, f"int event(void) {{ return {value}; }}", "-Wl,-soname,"+lib)
(work/"unneeded").mkdir(exist_ok=True)
sources = {}
for name, path in (("normal",old),("extra",str(work/"A")+":"+str(work/"unneeded")),("absent",None),("empty","")):
    options = ["-Wl,--enable-new-dtags,-rpath,"+path] if path is not None else []
    library(work/f"{name}.so", "extern int event(void); int observe(void){return event();}",
            *options, "-L"+str(work/"A"), "-l:"+lib)
    sources[name] = (work/f"{name}.so").read_bytes()
run(["cc","-xc","-","-ldl","-o",work/"call"],data="""
#include <stdio.h>
#include <dlfcn.h>
int main(int argc, char **argv) {
    void *handle = dlopen(argv[1],RTLD_NOW);
    int (*f)(void) = handle ? dlsym(handle,"observe") : NULL;
    if (!f) return 2;
    printf("%d\\n", f());
}
""")
pool, _, _ = dynamic(sources["normal"])
assert pool.count(old.encode()+b"\0")==1 and len(old)==len(new)
sources["split"] = independent_pool(sources["normal"],pool.replace(old.encode()+b"\0",new.encode()+b"\0"),sections)

# The runtime dynsym and its hash links remain intact. Give a separate one-byte
# packaging metadata section the name .dynsym. Its own declared alignment is 1.
def distinct_symbol_name(original):
    data = bytearray(original)
    shoff,stride,rows = sections(original)
    symidx, = [i for i,x in enumerate(rows) if x[1] == 11]
    namesidx, = struct.unpack_from("<H",data,62)
    names = rows[namesidx]
    strings = data[names[4]:names[4]+names[5]]
    tab=bytearray(data[shoff:shoff+stride*len(rows)])
    struct.pack_into("<I",tab,symidx*stride,len(strings))
    strings += b".package-symbols\0"
    struct.pack_into("<QQ",tab,namesidx*stride+24,len(data),len(strings))
    data.extend(strings)
    data.extend(bytes((-len(data))%8+1))
    off=len(data)
    data.extend(b"!"+bytes(6))
    tab.extend(struct.pack("<II4QII2Q",rows[symidx][0],1,0,0,off,1,0,0,1,0))
    struct.pack_into("<Q",data,40,len(data))
    struct.pack_into("<H",data,60,len(rows)+1)
    return data+tab
sources["separate-symbols"]=distinct_symbol_name(sources["normal"])
arguments = {
    "change": ("normal",["--set-rpath",new]),
    "same": ("normal",["--set-rpath",old]),
    "tag": ("normal",["--force-rpath","--set-rpath",old]),
    "append": ("normal",["--add-rpath",new]),
    "first": ("absent",["--set-rpath",new]),
    "first-empty": ("absent",["--set-rpath",""]),
    "first-add-empty": ("absent",["--add-rpath",""]),
    "stored-empty": ("empty",["--set-rpath",""]),
    "repeat-set": ("normal",["--set-rpath",old,"--set-rpath",new]),
    "repeat-add": ("normal",["--add-rpath",empty,"--add-rpath",new]),
    "conflict": ("normal",["--add-rpath",new,"--set-rpath",old]),
    "reverse-conflict": ("normal",["--set-rpath",new,"--add-rpath",old]),
    "remove": ("normal",["--set-rpath",new,"--remove-rpath"]),
    "shrink": ("extra",["--shrink-rpath","--set-rpath",new,"--remove-rpath"]),
    "absent-shrink": ("absent",["--set-rpath",new,"--shrink-rpath"]),
    "split-named-identity": ("split",["--set-rpath",new]),
    "split-linked-identity": ("split",["--set-rpath",old]),
    "separate-symbols": ("separate-symbols",["--set-rpath",new]),
    "later-clear-fails": ("normal",["--set-rpath",new,"--clear-symbol-version","observe"]),
    "earlier-interpreter-fails": ("normal",["--set-interpreter","/normal/loader","--set-rpath",new]),
    "output-open-fails": ("normal",["--set-rpath",new]),
}

tools = {"upstream":work/"upstream/patchelf","selected":work/"selected",
         "candidate":work/"editor/.lake/build/bin/patchelf"}
printable = lambda raw: raw.decode("utf8","backslashreplace").replace(str(work),"$WORK")
results = {}
for case,(source,args) in arguments.items():
    results[case] = {}
    for label,tool in tools.items():
        src, out = work/"source.so", work/"out.so"
        src.write_bytes(sources[source])
        out.write_bytes(b"sentinel")
        os.utime(out,ns=(10**9,10**9))
        dest=work/"no-parent/out" if case=="output-open-fails" else out
        flags=["--print-rpath",*args,"--output",dest,src]
        modes={}
        def guest(path):
            p = run([work/"call",path],ok=False)
            return p.stdout.strip() if p.returncode==0 else f"exit {p.returncode}"
        expected_src=src.read_bytes()
        for mode in ["quiet","option","environment"]:
            out.write_bytes(b"sentinel");os.utime(out,ns=(10**9,10**9))
            env = ENV | ({"PATCHELF_DEBUG":""} if mode=="environment" else {})
            result=run([tool,*(["--debug"] if mode=="option" else []),*flags],env=env,ok=False,text=False)
            assert src.read_bytes()==expected_src
            msg=printable(result.stderr).splitlines()
            touched=out.stat().st_mtime_ns!=10**9
            if result.returncode:
                assert not touched and out.read_bytes()==b"sentinel"
            modes[mode]=dict(status=result.returncode,stdout=printable(result.stdout),stderr=msg,
                targets=[l for l in msg if l.startswith("new rpath is '")],saved=touched,
                source_guest=guest(src),out_guest=guest(out) if touched else None,
                output_digest=hashlib.sha256(out.read_bytes()).hexdigest(),
                final_path=run([tools["upstream"],"--print-rpath",out]).stdout if touched else None)
        assert modes["option"]==modes["environment"]
        assert {k:v for k,v in modes["quiet"].items() if k not in ("stderr","targets")} == {k:v for k,v in modes["option"].items() if k not in ("stderr","targets")}
        results[case][label]=modes
    x,y,z=(results[case][name]["option"] for name in tools)
    print(case,x["status"],z["status"],x["targets"],z["targets"],x["out_guest"],z["out_guest"])
    if case == "separate-symbols":
        assert x["targets"] == [] and z["targets"]==["new rpath is '$ORIGIN/B'"]
        assert x["source_guest"] == z["source_guest"] == "31" and x["status"]==1 and z["out_guest"]=="79"
    else:
        assert x["targets"]==z["targets"],case
    if case == "later-clear-fails":
        assert x["stderr"][-1]==z["stderr"][-1]=="patchelf: cannot find section '.gnu.version'"
        assert not x["saved"] and not z["saved"] and x["targets"]==["new rpath is '$ORIGIN/B'"]
    if case == "earlier-interpreter-fails":
        assert x["status"]==z["status"]==1 and not x["targets"] and not z["targets"]
    if case == "split-linked-identity":
        assert x["out_guest"]=="31" and z["status"]==1 and x["targets"]==["new rpath is '$ORIGIN/A'"]
    if case == "split-named-identity":
        assert x["out_guest"]=="31" and z["out_guest"]=="79" and not x["targets"]
    if case == "remove":
        assert x["final_path"]==z["final_path"]=="\n" and not x["targets"]
    if case == "shrink":
        assert x["final_path"]==z["final_path"]==str(work/"A")+"\n" and x["out_guest"]==z["out_guest"]=="31"
    assert {k:v for k,v in y.items() if k not in ("stderr","targets")} == {k:v for k,v in z.items() if k not in ("stderr","targets")},case
    assert [l for l in y["stderr"] if not l.startswith("new rpath is '")]==[l for l in z["stderr"] if not l.startswith("new rpath is '")],case
(work/"observations.json").write_text(json.dumps(results,indent=2))
