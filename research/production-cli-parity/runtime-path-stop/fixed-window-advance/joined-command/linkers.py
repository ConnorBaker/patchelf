"""Build ordinary NOW DSOs with GNU BFD and the Lean SDK's LLVM LLD on AArch64."""
import subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
sdk,out=map(lambda p:Path(p).resolve(),sys.argv[1:])
out.mkdir(exist_ok=False)
def call(*args):
    subprocess.run(args,cwd=out,check=True)
for name in ("client","provider"):
    src=subprocess.check_output(["git","-C",here,"show",
        f"7ab302ef:research/production-cli-parity/runtime-path-stop/linker-got/{name}.s"])
    (out/(name+".s")).write_bytes(src)
    call("aarch64-linux-gnu-as","-o",name+".o",name+".s")
for family,link in [("bfd","aarch64-linux-gnu-ld"),("lld",sdk/"bin/ld.lld")]:
    call(link,"-shared","--hash-style=sysv","-soname","libval.so","-o",family+"-provider.so","provider.o")
    for opt in ("unstripped","stripped"):
        call(link,"-shared","--hash-style=sysv","-z","now","-rpath","$ORIGIN",*(["-s"] if opt=="stripped" else []),
             "-o",family+"-"+opt+".so","client.o",family+"-provider.so")
(out/"libval.so").write_bytes((out/"bfd-provider.so").read_bytes())
