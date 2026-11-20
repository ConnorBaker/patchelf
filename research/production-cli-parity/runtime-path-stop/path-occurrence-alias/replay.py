"""Build the four sources and compare two ordinary editors on native Linux/AArch64."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess

ap = argparse.ArgumentParser(description=__doc__)
for key in ("cpp","lean","work"):
    ap.add_argument(key,type=Path)
a = ap.parse_args()
work = a.work.resolve()
work.mkdir(exist_ok=True)
assert not any(work.iterdir())
env = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
def run(*argv):
    return subprocess.check_output(argv,cwd=work,env=env,text=True).strip()

(work/"app.c").write_text('#include <stdio.h>\nextern int selected(void);\nint main(void){printf("%d\\n",selected());}\n')
(work/"lib.c").write_text('int selected(void){return VALUE;}\n')
for directory,code in (("one",35),("two",88),("new",73)):
    (work/directory).mkdir()
    run("cc","-shared","-fPIC",f"-DVALUE={code}","lib.c","-o",directory+"/liboccurrence.so")
run("cc","app.c","-Lone","-loccurrence","-Wl,-rpath,$ORIGIN/one,-soname,$ORIGIN/two","-o","ordinary")

def declarations(data):
    sh = struct.unpack_from("<Q",data,40)[0]
    step,count = struct.unpack_from("<HH",data,58)
    secs = [struct.unpack_from("<IIQQQQIIQQ",data,sh+step*i) for i in range(count)]
    [dy] = [r for r in secs if r[1] == 6]
    pool = secs[dy[6]]
    rows = []
    for at in range(dy[4],dy[4]+dy[5],16):
        tag,index = struct.unpack_from("<QQ",data,at)
        if not tag:
            return rows,at,data[pool[4]:pool[4]+pool[5]],dy[4]+dy[5]
        rows.append((tag,index,at))
    raise ValueError("unterminated DYNAMIC")

def observation(path,exe):
    rows,_,pool,_ = declarations(path.read_bytes())
    return dict(paths=[(tag,pool[index:pool.index(0,index)].decode()) for tag,index,_ in rows if tag in (15,29)],
                printed=run(exe,"--print-rpath",path),provider=int(run(path)))

base = bytearray((work/"ordinary").read_bytes())
rows,at,pool,end = declarations(base)
[(_,two,soname)] = [r for r in rows if r[0] == 14]
[(_,one,_)] = [r for r in rows if r[0] == 29]
assert at+48 <= end
struct.pack_into("<QQ",base,at,15,two)
old_suffix = one+len("$ORIGIN/one")-1
other_suffix = pool.index(b"__cxa_finalize\0")+len("__cxa_finalize")-1
assert pool[old_suffix:old_suffix+2] == pool[other_suffix:other_suffix+2] == b"e\0"
cases = {}
for name,index,hidden in (("soname-disjoint",other_suffix,0),("soname-shared",old_suffix,0),
                         ("inactive-disjoint",other_suffix,0),("inactive-shared",other_suffix,1)):
    data = base.copy()
    struct.pack_into("<Q",data,soname+8,index)
    if name.startswith("inactive"):
        struct.pack_into("<QQ",data,at+32,hidden,old_suffix)
    src = work/name
    src.write_bytes(data)
    src.chmod(0o755)
    cases[name]=src
for prefix in ("soname","inactive"):
    left,right=(cases[prefix+"-"+x].read_bytes() for x in ("disjoint","shared"))
    assert len(left)==len(right) and sum(x!=y for x,y in zip(left,right))==1

report = {}
for editor,exe in (("cpp",a.cpp),("lean",a.lean)):
    report[editor]={}
    for name,src in cases.items():
        shared = name.endswith("-shared")
        current=src
        stages=[observation(src,exe)]
        for i,opts in enumerate(([],["--force-rpath"])):
            target = work/(editor+"-"+name+str(i))
            run(exe,*opts,"--set-rpath","$ORIGIN/new","--output",target,current)
            stages.append(observation(target,exe))
            current=target
        assert [x["provider"] for x in stages] == [35,73,73 if shared else 88], (editor,name,stages)
        report[editor][name]=stages
assert report["cpp"]==report["lean"]
print(json.dumps(report,sort_keys=True,indent=2))
