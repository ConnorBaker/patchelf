"""Link this benchmark against the exact project objects used by a built Patchelf CLI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
for key in ("sdk","project","out"):
    parser.add_argument("--"+key,type=Path,required=True)
args=parser.parse_args()
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
root=Path(__file__).resolve().parent
proj=args.project.resolve()
sdk=args.sdk.resolve()
env=dict(os.environ,LEAN_PATH=str(proj/".lake/build/lib/lean"))
def run(*cmd):
    subprocess.run(list(map(str,cmd)),check=True,cwd=out,env=env)
run(sdk/"bin/lean","--root="+str(root),"-c",out/"Bench.c",root/"Bench.lean")
run(sdk/"bin/leanc","-O3","-DNDEBUG","-c",out/"Bench.c","-o",out/"Bench.o")
line=json.loads((proj/".lake/build/bin/patchelf.trace").read_text())["log"][0]["message"]
link=shlex.split(line.removeprefix(".> "))
# A copied production tree may have moved since Lake wrote the captured recipe.
main=next(x for x in link if x.endswith("/Patchelf/Main.c.o.export"))
old=main.split("/.lake/build/ir/")[0]
link=[x.replace(old+"/.lake/",str(proj)+"/.lake/") for x in link]
link[0]=str(sdk/"bin/clang")
sysroot=link[link.index("--sysroot")+1]
link=[x.replace(sysroot,str(sdk)) for x in link]
index=next(i for i,x in enumerate(link) if x.endswith("/Patchelf/Main.c.o.export"))
link[index]=str(out/"Bench.o")
for mode in ("time","alloc"):
    flags=[] if mode=="time" else ["-DCOUNT_ALLOC"]
    run(sdk/"bin/leanc","-O3",*flags,"-c",root/"alloc.c","-o",out/"alloc.o")
    link[2]=str(out/mode)
    extras=[] if mode=="time" else ["-Wl,--wrap=mi_malloc","-Wl,--wrap=mi_malloc_small"]
    run(*link,str(out/"alloc.o"),*extras)
print({mode:hashlib.sha256((out/mode).read_bytes()).hexdigest() for mode in ("time","alloc")})
