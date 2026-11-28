"""Replay the per-object GNU query modes and the package-level explicit rename law."""
import os
from pathlib import Path
import runpy
import subprocess as sp
import struct
import sys
import tempfile

from compare import HERE, SDK
from metadata import functions

LINKED = HERE.parents[1] / "compact-editor/rename-lookup"


def check(root, prior=None):
    native = runpy.run_path(str(LINKED / "unchanged-index/replay.py"))
    earlier = runpy.run_path(str(LINKED / "replay.py"))
    env = runpy.run_path(str(HERE / "symbol-rename.py"))["compile_cached"](root, provider=True)
    source = HERE / "GnuProvider.lean"
    lean = [SDK / "lean", "-DwarningAsError=true", "--run", source]
    os.environ["PATH"] = str(SDK) + os.pathsep + os.environ["PATH"]
    native["build_guest"](root)
    native["merged_versions"](root, root / "map")
    a, b = [root / d for d in ("merge-source", "merge-target")]
    name = native["LIB"]
    def pair(provider):
        return sp.run([*lean,"pair",a/"client.so",b/"client.so",a/name,provider,"vAb","vBA",
                       "131072","131080",a/"unversioned-vBA"], cwd=root, env=env, capture_output=True, text=True)
    raw = pair(b/name)
    assert raw.returncode == 0 and raw.stdout.count("Except.ok") == 2 and "missing or duplicate dynamic tag" in raw.stdout, raw
    unchanged = pair(a/name)
    assert unchanged.returncode != 0 and "consulted definitions disagree" in unchanged.stderr, unchanged
    print(raw.stdout.strip())
    before, clean, conflict = [root / n for n in ("before.so", "clean.so", "conflict.so")]
    earlier["fixture"](before, "gnu", earlier["library"])
    earlier["one_bucket"](before, clean, b"zzzz")
    earlier["one_bucket"](before, conflict, b"padding_export_10")
    def ordinal(file, symbol):
        i, = [i for i, (_, _, name, _) in functions(file).items() if name == symbol]
        return i
    i, j = ordinal(a/name, "vAb@V1"), ordinal(a/name, "vBA@@V2")
    x, y, z = [ordinal(before, s) for s in ("vapi@V1","vapi@@V2","padding_export_10@@V2")]
    for file, spelling, winners in [(a/name,"vAb",[i,None,i,None]),(a/name,"vBA",[j,j,None,j]),
            (b/name,"vBA",[i,j,i,j]),(before,"vapi",[x,y,x,y]),(clean,"zzzz",[x,y,x,y]),
            (conflict,"padding_export_10",[x,None,x,z])]:
        observed = sp.check_output([*lean,file,spelling], cwd=root, env=env, text=True).split()
        expected = ["-" if k is None else str(k) for k in winners]
        assert observed == expected, (file, spelling, observed, expected)
        print(file.parent.name, file.name, spelling, *observed)

    if prior:
        gen = HERE.parents[1]/"production-cli-parity/runtime-path-stop/version-symbol-association/export-reader.py"
        visit = runpy.run_path(str(gen))["main"]
        visit.__globals__["script"] = gen
        def reader(file,changed):
            result = sp.check_output([*lean,file,"api"],cwd=root,env=env,text=True).split()
            assert result == ("1 1 - 1" if changed else "1 1 1 -").split(), (file,result)
        case = root/"provider-roles"
        case.mkdir()
        visit(case,[prior],reader)
        # Erase only the GNU bloom filter. Both the true lookup and fixed-point reader lose api.
        raw=bytearray((case/"disjoint").read_bytes())
        shoff=struct.unpack_from("<Q",raw,40)[0]
        countsh=struct.unpack_from("<H",raw,60)[0]
        h,=(struct.unpack_from("<Q",raw,shoff+64*i+24)[0] for i in range(countsh)
            if struct.unpack_from("<I",raw,shoff+64*i+4)[0]==0x6ffffff6)
        count=struct.unpack_from("<I",raw,h+8)[0]
        raw[h+16:h+16+8*count]=bytes(8*count)
        stale=case/"stale.so"; stale.write_bytes(raw)
        p=sp.run([*lean,stale,"api"],cwd=root,env=env,capture_output=True,text=True)
        assert p.returncode and "hash" in p.stderr,p
        q=sp.run([sys.executable,"-c","import ctypes,sys; ctypes.CDLL(sys.argv[1]).api()",stale],capture_output=True,text=True)
        assert q.returncode and "undefined symbol: api" in q.stderr,q
        print("Runtime export version and actual GOT agree on all five states; stale GNU bloom rejected")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-package-raw-symbols-") as directory:
        check(Path(directory),Path(sys.argv[1]).resolve() if len(sys.argv)==2 else None)
