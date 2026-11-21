"""Strict replay of the eleven-module section geometry experiment on Lean 4.29.1."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = Path(sp.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
sdk = Path(sys.argv[1]).resolve() / "bin"
pin = "87a36c08603b3eb9d66351c56a867c80dec9245e"
modules = "Layout Writer Reader Basic InterpSection Serialize Decode ByteLevel SchemaDSL Schemas ClassView".split()
cases = {"i386": "no-rpath-prebuild/no-rpath-i386", "powerpc": "no-rpath-prebuild/no-rpath-powerpc",
         "amd64": "no-rpath-prebuild/no-rpath-amd64", "ppc64": "endianness/ppc64/main"}

def blob(rev, f):
    return sp.check_output(["git", "-C", repo, "show", f"{rev}:{f}"])

with TemporaryDirectory() as tmp:
    t = Path(tmp)
    root = t / "lean"
    base = root / "Patchelf/Elf"
    base.mkdir(parents=True)
    env = {**os.environ, "LEAN_PATH": str(root), "PATH": str(sdk) + ":" + os.environ["PATH"]}
    def run(args):
        return sp.check_output(args, cwd=root, env=env)
    def build(names):
        for name in names:
            f = Path("Patchelf/Elf") / name
            run([sdk / "lean", "-DwarningAsError=true", "-o", f.with_suffix(".olean"), f.with_suffix(".lean")])
    for name in modules:
        f = (base / name).with_suffix(".lean")
        f.write_bytes(blob(pin, f.relative_to(t)))
    for f in ["Check.lean", "ReaderProbe.lean"]:
        shutil.copyfile(here / f, root / f)
    names = list(cases) + [f+"-cut" for f in cases]
    for name, path in cases.items():
        b = blob("2b4b49d3", "tests/" + path)
        (root / name).write_bytes(b)
        wide = b[4] == 2
        order = "little" if b[5] == 1 else "big"
        def num(o, n):
            return int.from_bytes(b[o:o+n], order)
        end = num(40 if wide else 32, 8 if wide else 4) + num(58 if wide else 46, 2) * num(60 if wide else 48, 2)
        (root / (name+"-cut")).write_bytes(b[:end-1])
    for mode in ["original", "shared"]:
        if mode == "shared":
            sp.run(["git", "apply", "--unsafe-paths", here/"product.patch"], cwd=t, check=True)
        build(modules if mode == "original" else modules[-3:])
        run([sdk/"lean", "-DwarningAsError=true", "-o", "Check.olean", "Check.lean"])
        run([sdk/"leanchecker", "Check"])
        data = run([sdk/"lean", "-DwarningAsError=true", "--run", "ReaderProbe.lean", *names])
        assert data == (here/"old.log").read_bytes()
        print(mode, "six universal equations and 13 finite observations")
    if len(sys.argv) > 2:
        native = Path(sys.argv[2]).resolve()
        assert hashlib.sha256(native.read_bytes()).hexdigest() == "ad0781fb1315bb899cef974e1f61c2e2c4db4eadb9b50993011198389d555a25"
        results = []
        for name in names:
            p = sp.run([native, "--print-needed", name], cwd=root, stdout=sp.PIPE, stderr=sp.STDOUT)
            results.extend([name, p.stdout.decode().rstrip(), "status " + str(p.returncode)])
        assert "\n".join(results) + "\n" == (here/"native.log").read_text()
        print("eight ordinary selected native controls")
