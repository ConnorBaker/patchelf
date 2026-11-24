"""Compare executable locality algebras at the pinned GNU ELF editor. Never writes the Mathlib checkout."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import package
import replay as base


def run(*args, **kw):
    return subprocess.run(args,check=True,**kw)


def math_paths(math, tmp, env):
    assert run("git","-C",math,"rev-parse","HEAD",capture_output=True,text=True).stdout.strip() == "25af27fb7047bced697eba2c9c7932584be12c21"
    roots = [math,*math.glob(".lake/packages/*")]
    upper = tmp/"upper"
    upper.mkdir()
    paths = [upper,*[r/".lake/build/lib/lean" for r in roots]]
    env["LEAN_PATH"] += ":"+":".join(map(str,paths))
    seen, missing = set(), []
    def visit(name):
        if name in seen:
            return
        p = Path(*name.split(".")).with_suffix(".lean")
        root = next((r for r in roots if (r/p).is_file()),None)
        if root is None:
            return
        seen.add(name)
        for dep in re.findall(r"^\s*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+([^\s]+)",(root/p).read_text().split("/-!")[0],re.M):
            visit(dep)
        if not (root/".lake/build/lib/lean"/p.with_suffix(".olean")).is_file():
            missing.append((root,p))
    visit("Mathlib.Data.W.Basic")
    if len(missing) > 32:
        raise RuntimeError(f"Bounded comparison would require {len(missing)} cold modules. Use the partially built pinned checkout.")
    for root,p in missing:
        key = p.parts[0]
        existing = root/".lake/build/lib/lean"/key
        if existing.is_dir() and not (upper/key).exists():
            run("cp","-rs",existing,upper/key)
        out = (upper/p).with_suffix(".olean")
        out.parent.mkdir(exist_ok=True,parents=True)
        run("lean","-j1","-DautoImplicit=false","-R",root,"-o",out,root/p,cwd=root,env=env)
    print("missing modules built privately",len(missing))


def compare(work,variant,math):
    root = work/"editor"
    root.mkdir()
    run("tar","-xf","-","-C",root,input=run("git","-C",base.ROOT,"archive",base.RELEASE+":editor",capture_output=True).stdout)
    run("patch","--fuzz=0","-p1","-i",HERE.parent/"demand.patch",cwd=root)
    run("lake","build","patchelf",cwd=root)
    libs = root/".lake/build/lib/lean"
    native = root/".lake/build/bin/patchelf"
    base.verify(native,"demand")
    source = root/"Editor/AreaQuery.lean"
    (work/"Control.lean").write_text(source.read_text().replace("Acquisition","Control"))
    run("patch","--fuzz=0",source,HERE/(variant+".patch"))
    watch = math/".lake/packages/batteries/.lake/build/lib/lean"
    env = dict(os.environ,LEAN_PATH=f"{work}:{libs}:{watch}")
    if variant == "wtype":
        math_paths(math,work,env)
        for name in ["AreaQuery","Dynamic"]:
            p = Path("Editor")/(name+".lean")
            if name == "Dynamic":
                text = (root/p).read_text()
                before = "debugWords,bind,Except.bind,pure,Except.pure]\n    rfl"
                assert text.count(before) == 1
                (root/p).write_text(text.replace(before,before.split("\n")[0]))
            run("lean","-DwarningAsError=true","-o",libs/p.with_suffix(".olean"),p,cwd=root,env=env)
    else:
        run("lake","build","patchelf",cwd=root)
    for name,p in [("Control",work/"Control.lean"), ("Matched",HERE/"Matched.lean"),
                   ("Frame",HERE.parents[4]/"no-clobber/owner-move/source-proof/Frame.lean"),("Local",HERE.parent/"Local.lean")]:
        if p.parent != work:
            shutil.copyfile(p,work/(name+".lean"))
        run("lean","-DwarningAsError=true","-o",name+".olean",name+".lean",cwd=work,env=env)
    if variant == "reader":
        run("lean","-DwarningAsError=true","-R",HERE,HERE/"Receipt.lean",cwd=work,env=env)
    modules = run("lean",HERE/"Modules.lean",cwd=work,env=env,capture_output=True,text=True).stdout.splitlines()
    print("Actual editor plus fixed inspection import:",len(set(modules)),"modules")
    assert len(set(modules)) == (2421 if variant == "wtype" else 1072)
    for label,path,src,expected,_ in package.sources(work):
        out = work/(label+"-out.so")
        if variant == "wtype":
            run("lean","--run",HERE/"Edit.lean",src,path,out,env=env)
        else:
            for flags in [[],["--print-rpath"]]:
                result = run(native,*flags,"--set-rpath",path,"--output",out,src,capture_output=True)
                assert not result.stderr and result.stdout == ((package.fit.OLD+"\n").encode() if flags else b"")
                assert out.read_bytes() == expected
        assert out.read_bytes() == expected and package.fit.guest(out) == (29,36)
        print(run("lean","--run",HERE.parent/"Inspect.lean",src,out,env=env,capture_output=True,text=True).stdout.strip())

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant",choices=["wtype","fold","reader"])
    parser.add_argument("--mathlib",type=Path,default=Path.home()/"Packages/mathlib4")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-query-library-") as w:
        compare(Path(w),args.variant,args.mathlib.resolve())
