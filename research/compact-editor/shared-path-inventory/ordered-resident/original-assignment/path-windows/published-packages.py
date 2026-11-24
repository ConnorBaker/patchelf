"""Rebuild GNU provider and shared-symbol examples and compare the ordinary editor with its source constructors."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
sys.path.insert(0, str(REPO/"editor/tests"))
from comparison import dynamic, sections
from named_paths import independent_pool

TARGET = "$ORIGIN/a-longer-provider-directory"

def run(args, **kw):
    return subprocess.run(args, text=True, capture_output=True, check=True, **kw)

def fixtures(work):
    for directory, value in [("old", 31), ("new", 79), ("a-longer-provider-directory", 79)]:
        dst = work/directory
        dst.mkdir()
        (dst/"peer.c").write_text(f"int peer(void) {{ return {value}; }}\n")
        run(["cc", "-shared", "-fPIC", "-nostdlib", "-Wl,-soname,libpeer.so", "-o",
             directory+"/libpeer.so", directory+"/peer.c"], cwd=work)
    (work/"import.c").write_text("extern int peer(void); int foo(void) { return peer(); }\n")
    for name, tags in [("import.so", "enable"), ("legacy.so", "disable")]:
        run(["cc", "-shared", "-fPIC", "-nostdlib", f"-Wl,--{tags}-new-dtags,-rpath,$ORIGIN/old",
             "-o", name, "import.c", "-Lold", "-Wl,--no-as-needed", "-lpeer"], cwd=work)
    shutil.copyfile(REPO/"tests/shared-rpath.c", work/"shared-rpath.c")
    run(["cc", "-fPIC", "-g", "-O2", f"-fdebug-prefix-map={work}=/fixture",
         "-c", "shared-rpath.c", "-o", "shared.o"], cwd=work)
    run(["cc", "-shared", "-Wl,--disable-new-dtags,-rpath=a_symbol_name", "-o", "shared.so", "shared.o"], cwd=work)
    original = (work/"import.so").read_bytes()
    pool = dynamic(original)[0]
    for label, text in [("agree", TARGET), ("refuse", "x"+TARGET[1:])]:
        (work/(label+".so")).write_bytes(independent_pool(original, pool+text.encode()+b"\0", sections))

def loaded(path, shared, override=None, missing=False):
    env = {k:v for k,v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD")}
    if override:
        env["LD_LIBRARY_PATH"] = str(override)
    action = "import ctypes as c,sys; lib=c.CDLL(sys.argv[1]); print(lib.foo())"
    if shared:
        action += "; c.c_int.in_dll(lib,'a_symbol_name').value=73; print(lib.foo())"
    return subprocess.run([sys.executable, "-c", action, path], cwd="/", env=env, capture_output=True, text=True, check=not missing)

def check(editor, work, constructors):
    native = editor/".lake/build/bin/patchelf"
    env = {k:v for k,v in os.environ.items() if k != "PATCHELF_DEBUG"}
    fixtures(work)
    outcomes = []
    if constructors is not None:
        library = run(["lake","env","printenv","LEAN_PATH"],cwd=editor/"proofs").stdout.strip()
        if constructors:
            library = str(Path(constructors).resolve())+os.pathsep+library
        proofenv = env | {"LEAN_PATH":library}
    for label, filename, target in [("fit", "import.so", "$ORIGIN/new"), ("grow", "import.so", TARGET),
        ("shared", "shared.so", "a_very_big_rpath_that_is_larger_than_original"),
        ("agree", "agree.so", TARGET), ("refuse", "refuse.so", TARGET),
        ("retag", "legacy.so", "$ORIGIN/old"), ("identity", "import.so", "$ORIGIN/old")]:
        source = work/filename
        shared = label == "shared"
        old = "a_symbol_name" if shared else "$ORIGIN/old"
        assert loaded(source, shared).stdout == ("0\n73\n" if shared else "31\n")
        for force in ([False] if label in ("agree", "refuse", "retag", "identity") else [False, True]):
            flag = ["--force-rpath"] if force else []
            name = label+("-rpath" if force else "-runpath")
            dest = work/(name+".so")
            dest.write_bytes(b"prior")
            inplace = work/"in-place.so"
            quiet = work/"quiet.so"
            for f in [inplace,quiet]:
                shutil.copyfile(source,f)
            if label in ("retag","identity"):
                entries = run(["readelf","-dW",source]).stdout
                assert ("(RPATH)" in entries) == (label == "retag")
                assert ("(RUNPATH)" in entries) == (label == "identity")
                os.utime(quiet, ns=(1_000_000_000, 1_000_000_000))
            for argv, path, prints in [(["--output",dest,source],dest,True),([inplace],inplace,True),([quiet],quiet,False)]:
                p = subprocess.run([native,*(["--print-rpath"] if prints else []),*flag,"--set-rpath",target,*argv],
                                   env=env,capture_output=True,text=True)
                assert p.stdout == (old+"\n" if prints else "")
                if label == "refuse":
                    assert p.returncode == 1 and p.stderr == "patchelf: emitted named path differs\n"
                    assert path.read_bytes() == (b"prior" if path == dest else source.read_bytes())
                else:
                    assert p.returncode == 0 and p.stderr == ""
            if label != "refuse":
                assert dest.read_bytes() == inplace.read_bytes() == quiet.read_bytes()
                assert run([native,"--print-rpath",dest],env=env).stdout == target+"\n"
                entries = run(["readelf","-dW",dest]).stdout
                assert ("(RPATH)" in entries) == force and ("(RUNPATH)" in entries) != force
                same = label in ("retag","identity")
                assert loaded(dest, shared).stdout == ("0\n73\n" if shared else ("31\n" if same else "79\n"))
                if same:
                    assert loaded(source, False, work/"new").stdout == ("31\n" if label == "retag" else "79\n")
                    assert loaded(dest, False, work/"new").stdout == "79\n"
                    assert (dest.read_bytes() == source.read_bytes()) == (label == "identity")
                    assert (quiet.stat().st_mtime_ns == 1_000_000_000) == (label == "identity")
                if not shared:
                    assert loaded(dest, False, work/"old").stdout == ("79\n" if force else "31\n")
            if constructors is not None:
                case = "|".join([name,str(source),str(dest),target,str(force).lower()])
                result = run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000",HERE/"PublishedCases.lean"],
                             cwd=editor/"proofs", env=proofenv | {"ELF_PATH_CASE":case})
                if label == "refuse":
                    assert loaded(Path(str(dest)+".raw"),False).stdout == "79\n"
                outcomes.append(result.stdout.strip())
    peer = work/"a-longer-provider-directory/libpeer.so"
    peer.rename(peer.with_suffix(".withdrawn"))
    for name in ["grow-rpath.so","grow-runpath.so"]:
        assert loaded(work/name,False,missing=True).returncode != 0
    assert loaded(work/"import.so",False).stdout == "31\n"
    return outcomes

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor",type=Path,help="built editor directory with standalone proofs")
    parser.add_argument("--constructors", nargs="?", const="", metavar="MODULES",
                        help="also check both source constructors, optionally adding a directory of compiled modules first")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-published-paths-") as tmp:
        results = check(args.editor.resolve(), Path(tmp), args.constructors)
    for result in results:
        print(result)
