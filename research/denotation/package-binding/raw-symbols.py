"""Replay the per-object GNU query modes and the package-level explicit rename law."""
import os
from pathlib import Path
import runpy
import subprocess as sp
import tempfile

from compare import HERE, SDK
from metadata import functions

LINKED = HERE.parents[1] / "compact-editor/rename-lookup"


def check(root):
    native = runpy.run_path(str(LINKED / "unchanged-index/replay.py"))
    earlier = runpy.run_path(str(LINKED / "replay.py"))
    env = runpy.run_path(str(HERE / "symbol-rename.py"))["compile_cached"](root)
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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-package-raw-symbols-") as directory:
        check(Path(directory))
