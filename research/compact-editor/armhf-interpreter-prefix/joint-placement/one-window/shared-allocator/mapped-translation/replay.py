"""Check the prefix page interpretation on the actual candidate and original GNU files."""
import ctypes
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SDK, NATIVE = (Path(arg).resolve() for arg in sys.argv[1:])
BASE = "c8b905da8ac1dac9d56e61072c52fb2562213d92"
repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
spec = runpy.run_path(str(HERE.parent / "replay.py"))
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(NATIVE.read_bytes()) == "d03bf93ccabc96f978085624df96b3129ac35d0be7cd3ca8eb123718d118852e"

with tempfile.TemporaryDirectory(prefix="mapped-translation-") as temp:
    work = Path(temp)
    env = dict(os.environ, LEAN_PATH=str(work), PATH=os.pathsep.join([str(SDK), os.environ["PATH"]]))

    def run(*args, **opts):
        return subprocess.run(args, check=True, cwd=work, env=env, **opts)

    def source(path):
        return run("git", "-C", repo, "show", f"{BASE}:{path}", capture_output=True).stdout

    (work / "Editor").mkdir()
    header = source("editor/Editor/Header.lean")
    assert sha(header) == "db16bbda6e018c56d541c08a080119a4b56f7f7fe0e068301914f18dba886cc5"
    (work / "Editor/Header.lean").write_bytes(header + (HERE / "Header.suffix").read_bytes()
        + b"\n#print axioms Editor.Header.filePagesWith_translate\n#print axioms Editor.Header.pageSource_translate\n")
    for name in ("Editor/Header", "Bound", "Cases"):
        if name != "Editor/Header":
            (work / f"{name}.lean").write_bytes((HERE / f"{name}.lean").read_bytes())
        run("lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean")
    run("leanchecker", "--fresh", "Cases")

    stock = source("tests/no-rpath-prebuild/no-rpath-i386")
    originals = {"stock": stock, "three": spec["fixtures"]["guest_source"](stock),
                 "four": spec["fixtures"]["guest_source"](stock, True),
                 "armhf": source("tests/no-rpath-prebuild/no-rpath-armhf")}
    hashes = dict(stock="2dac27c9393058714abb70cd6bc10953987f29b94f62b687744d614b2b33cf58",
                  three="fbe3925542544928648e870b4226bf53e0b402058e7a5979a2635ee5895ddb28",
                  four="1a08c7de2d0d4af02ca99e98333e76bc10943b002f0ed37b34202913650b2886",
                  armhf="233fcdb664467c769e45a2943a3e3b9bf586c0fca3fda9abc73b7d39cce8f85f")
    for label, original in originals.items():
        (work / "original").write_bytes(original)
        cmd = [NATIVE, "--page-size", "4096", "--set-interpreter", spec["I"]]
        run(*cmd, "--output", "mid", "original")
        run(*cmd, "--set-rpath", spec["P"], "--output", "final", "original")
        assert sha((work / "final").read_bytes()) == hashes[label]
        for a, b in [("original", "mid"), ("mid", "final"), ("original", "final")]:
            log = run("lean", "--run", "Cases.lean", a, b, capture_output=True, text=True).stdout
            wanted = "false" if label == "armhf" and b == "final" else "true"
            assert f"translated={wanted}," in log, log
            print(label, a, b, log.rstrip())

    (work / "dyn.c").write_text("int f(void) { return 63; }\n")
    run("cc", "-shared", "-nostdlib", "-Wl,-soname,libf.so", "-o", "source.so", "dyn.c")
    path = b"/long" + b"q"*20000
    run(NATIVE, "--set-rpath", path, "--output", "out.so", "source.so")
    assert run(NATIVE, "--print-rpath", "out.so", capture_output=True).stdout == path+b"\n"
    log = run("lean", "--run", "Cases.lean", "source.so", "out.so", capture_output=True, text=True).stdout
    assert "translated=false" in log
    print(log.rstrip())
    for name in ["source.so", "out.so"]:
        assert ctypes.CDLL(str(work / name)).f() == 63
