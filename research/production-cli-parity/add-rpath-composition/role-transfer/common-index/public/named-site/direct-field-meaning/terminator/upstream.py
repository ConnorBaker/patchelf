"""Compare the two working split-table packages with the pinned upstream C++ editor."""
import argparse
import gzip
import json
import os
from pathlib import Path
import struct
import tempfile
import sys
import tarfile
import runpy
from replay import HERE, ORIGINAL, run, sha

UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"

def compare(editor, lean, modules):
    assert sha(editor.read_bytes()) == UPSTREAM
    build = runpy.run_path(str(HERE.parent / "split_rows.py"))["build"]
    with tarfile.open(HERE.parents[1] / "normal-native-8d616f014/three-fixtures.tar.gz") as t:
        src, provider = [t.extractfile(name).read() for name in ("source", "libpkgdep.so")]
    assert sha(src) == ORIGINAL
    baseline = json.load(gzip.open(HERE / "verified.json.gz"))
    outputs = {}
    with tempfile.TemporaryDirectory(prefix="patchelf-upstream-dynamic-stop-") as stage:
        for cut, flags in [(200, 6), (208, 0)]:
            key = f"{cut}-{flags}"
            p = Path(stage) / key
            p.mkdir()
            buf = build(src, cut)
            struct.pack_into("<I", buf, 64 + 4*56 + 4, flags)
            assert sha(buf) == baseline["cases"][key]["files"]["original.so"]["sha256"]
            (p / "source").write_bytes(buf)
            (p / "libpkgdep.so").write_bytes(provider)
            cmd = run([editor, "--add-rpath", "x", "--output", p/"out", p/"source"])
            assert cmd == [0, "", ""] and (p/"source").read_bytes() == buf
            moved = p.with_name(key + "-moved")
            p.rename(moved)
            f = moved/"out"
            probe = run([lean, "--run", HERE/"Probe.lean", f], env=dict(os.environ, LEAN_PATH=str(modules)))
            assert probe[0] == 0 and not probe[2]
            reading = json.loads(probe[1])
            code = "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())"
            package = run([sys.executable, "-IS", "-c", code, f], env={"PATH": "/usr/bin:/bin"})
            assert package[0] == 1 and "libpkgdep.so: cannot open shared object file" in package[2]
            assert reading["named"] == ["$NRIGIN:x"]
            assert reading["strings"]["linked"] == [[[1, "zibpkgdep.so"], [14, "$ORIGIN:x"], [29, None]]]
            assert reading["strings"]["mapped"] == [[[1, "libpkgdep.so"], [14, "$ORIGIN:x"], [29, "$NRIGIN:x"]]]
            outputs[key] = dict(source=sha(buf), output=sha(f.read_bytes()), size=f.stat().st_size,
                                command=cmd, named=reading["named"], strings=reading["strings"],
                                process=[package[0], package[2].splitlines()[-1]])
    return dict(binary=UPSTREAM, upstream="2b4b49d36b62690860414dd127f567be4f1f3208", cases=outputs)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("editor","lean","modules"):
        ap.add_argument(arg, type=Path)
    args = ap.parse_args()
    print(json.dumps(compare(args.editor.resolve(), args.lean.resolve(), args.modules.resolve()),indent=2))
