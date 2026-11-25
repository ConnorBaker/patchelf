"""Test the callback's source-derived space bound with actual CLI and loader reads."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
m = runpy.run_path(str(HERE.parents[1]/"replay.py"))
h, run, sha = (m[k] for k in ("h","run","sha"))
PAGES = [4096,8192,16384,32768,65536]


def room(src):
    _,_,ps,ss = h["directory"](src.read_bytes())
    loads = [p for _,p in ps if p[0] == 1 and p[6]]
    pages = [q for q in PAGES if all(p[3]%q == p[2]%q for p in loads)]
    dyn, = [s for _,s in ss if s[1] == 6]
    ver, = [s for _,s in ss if s[1] == 0x6ffffffd]
    arr, = [s for _,s in ss if s[1] == 15]
    load, = [p for p in loads if p[2] == arr[4] and p[3] == arr[3]]
    cap = min(origin%q for q in pages for origin in [load[2],load[3]])
    return dict(pages=pages,array=arr[3],cap=cap,defs=ver[5],strings=ss[dyn[6]][1][5])


def check(work, editors):
    h["sources"](work)
    m["compile_twins"](work)
    (work/"names").write_text("exported_api portable_package_api\n")
    src = work/"vexe-lld"
    renamed = work/"renamed"
    shutil.copy2(src,renamed)
    run(editors[0],"--rename-dynamic-symbols",work/"names",renamed)
    probe = HERE.parent/"renamed.c"
    run("cc","-Wall","-Werror","-shared","-fPIC",probe,"-ldl","-o",work/"look.so")
    cases = {}
    for name in ["vexe-lld","renamed","version-one","version-two"]:
        src = work/name
        source = room(src)
        limit = source["cap"]//8*8-source["defs"]-source["strings"]-9
        wanted_version = "MYAPP_2.0" if name == "version-two" else "MYAPP_1.0"
        env = h["FIXED"] | {"LD_PRELOAD":str(work/"look.so"),"RENAMED_EXPORT":"portable_package_api"}
        original = run(src,env=env).stdout
        assert (("portable_package_api" if name=="renamed" else "exported_api")+"@"+wanted_version+"=42").encode() in original
        results = {}
        for mode in ["ascii","utf8"]:
            for n in [limit,limit+1]:
                prefix = "$ORIGIN/"
                length = n-len(prefix)
                path = prefix+("r"*length if mode=="ascii" else "é"*(length//2)+"r"*(length%2))
                assert len(path.encode()) == n
                observations = []
                for editor in editors:
                    f = work/"edit";shutil.copy2(src,f)
                    res = subprocess.run([editor,"--print-rpath","--set-rpath",path,f],capture_output=True,env=h["FIXED"])
                    assert res.stdout==b"\n"
                    assert (res.returncode==0) == (n==limit), (name,limit,mode,n,res.stderr)
                    assert run(f,env=env).stdout==original
                    print_path = run(editor,"--print-rpath",f).stdout
                    assert print_path == ((path.encode() if n==limit else b"")+b"\n")
                    observations.append(dict(status=res.returncode,chars=len(path),bytes=n,file=sha(f),stderr=res.stderr.decode()))
                    assert (sha(f)==sha(src)) == (n>limit)
                assert all(row==observations[0] for row in observations)
                results[mode+str(n-limit)] = observations[0]
        cases[name]=dict(source=sha(src),geometry=source,limit=limit,original=original.decode().splitlines(),runs=results)
    return dict(editors=[sha(editor) for editor in editors],cases=cases)


if __name__ == "__main__":
    editors = [Path(name).resolve(strict=True) for name in sys.argv[1:]]
    assert editors and all(sha(e) in {"321bfcbc49efb6731ba7a4b080e02c4bee8984581732316c6d9c98acfb498eaa",
        "a4e6e50c20cf81e92aaa88f82e66fd6ed9f4215e07a55f542fcbfcaa9ed42735",
        "814bd8f8806a8f78a758756afaa3bd4afbddc1449f575250a6b85ce5d626d889",
        "d814a85538017647e37451cacb8589df45725baa8f814d1d05ec93db1c6650b3"} for e in editors)
    with TemporaryDirectory(prefix="patchelf-callback-room-") as tmp:
        print(json.dumps(check(Path(tmp),editors),indent=2))
