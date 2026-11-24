"""Replay the source-only retirement criterion on the POSIX publication and an ELF suffix subscriber."""
import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import tempfile

HERE = Path(__file__).resolve().parent


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


pub = module("publication", HERE.parent/"replay.py")
gnu = module("gnu_package", HERE.parents[2]/"check.py")


def check(w, args):
    pub.main(w, args)
    product = args.product or w/"editor"
    tool = product/".lake/build/bin/patchelf"
    env = dict(os.environ, LEAN_PATH=f"{w}:{product}/.lake/build/lib/lean")
    for name in ["Retirement", "SourceCheck"]:
        shutil.copyfile(HERE/(name+".lean"), w/(name+".lean"))
        pub.run("lean","-j1","-DwarningAsError=true","-o",name+".olean",name+".lean",env=env,cwd=w)
    pub.run("leanchecker","--fresh","Retirement",env=env,cwd=w)
    def original(src, path, yes, output, width):
        obs = pub.run("lean","--run","SourceCheck.lean",src,path,"yes" if yes else "no",output,cwd=w,env=env,capture_output=True,text=True)
        line = obs.stdout.splitlines()[-1]
        assert f"free={width} " in line
        print(line)
    moved = w/"moved"
    for case, name, yes in [("leading","new",True), ("directory","new",False), ("directory","other",True)]:
        prediction = w/"prediction.so"
        original(moved/(case+".so"), "$ORIGIN/"+name, yes, prediction,30)
        actual = moved/f"{case}-{name}-False-False.so"
        assert (prediction.read_bytes() == actual.read_bytes()) == yes

    build = w/"suffix"
    build.mkdir()
    gnu.providers(build)
    ordinary_run = gnu.run
    def with_soname(cmd, *args, **kwargs):
        if cmd[0] == "cc" and "-nostdlib" in cmd and "watch.o" in cmd:
            cmd = [*cmd, "-Wl,-soname,long-provider"]
        return ordinary_run(cmd, *args, **kwargs)
    gnu.run = with_soname
    src = build/"library.so"
    gnu.build(build,src,0,False,True)
    data = src.read_bytes()
    pool = gnu.sections(data)[1][".dynstr"]
    offset = data.index(gnu.OLD.encode()+b"\0",pool[4],pool[4]+pool[5])
    gnu.build(build,src,pool[3]+offset-pool[4],False,True)
    assert gnu.guest(src) == (17,36)
    prediction = w/"prediction.so"
    original(src,gnu.NEW,True,prediction,17)
    for flags in [[], ["--print-rpath"]]:
        out = build/"edited.so"
        cmd = pub.run(tool,*flags,"--set-rpath",gnu.NEW,"--output",out,src,capture_output=True)
        assert cmd.stdout == ((gnu.OLD+"\n").encode() if flags else b"") and not cmd.stderr
        assert out.read_bytes() == prediction.read_bytes()
        for flag, value in [("--print-rpath",gnu.NEW),("--print-needed","libfit.so"),("--print-soname","long-provider")]:
            assert pub.run(tool,flag,out,capture_output=True).stdout == (value+"\n").encode()
        assert b"[long-provider]" in pub.run("readelf","-dW",out,capture_output=True).stdout
    final = w/"suffix-moved"
    build.rename(final)
    assert gnu.guest(final/"edited.so") == (29,36)
    (final/"new/libfit.so").rename(final/"withdrawn")
    assert gnu.guest(final/"edited.so") is None
    print("Shared SONAME, NEEDED and original $ retained; exact ordinary output",pub.digest(final/"edited.so"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product",type=lambda p:Path(p).resolve())
    parser.add_argument("--batteries",type=Path,default=Path.home()/"Packages/mathlib4/.lake/packages/batteries")
    args = parser.parse_args()
    args.posix = True
    with tempfile.TemporaryDirectory(prefix="patchelf-retirement-") as temp:
        check(Path(temp),args)
