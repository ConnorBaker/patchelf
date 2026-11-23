"""Rebuild the two proof-affected modules and exercise their boundary on ARMhf."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BASE = "da16ea577"
ROUTE = ["--page-size", "4096", "--set-interpreter", "/lib/ld-linux-aarch64.so.1",
         "--set-rpath", "/foo:/bar:/xxxxxxxxxxxxxxx"]
FIXTURE = "tests/no-rpath-prebuild/no-rpath-armhf"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def original(name):
    return subprocess.check_output(["git", "-C", REPO, "show", f"{BASE}:{name}"])


def inputs():
    source = original(FIXTURE)
    yield "official", source
    for case, pos, value in [("ignored-padding", 9, 17), ("old-path", 0x135, source[0x135] ^ 1)]:
        b = bytearray(source)
        b[pos] = value
        yield case, b
    b = bytearray(source)
    sh = struct.unpack_from("<I", b, 32)[0]
    count = struct.unpack_from("<H", b, 48)[0]
    sections = [struct.unpack_from("<10I", b, sh + i*40) for i in range(count)]
    tab = next(s for s in sections if s[1] == 2)
    symbol = next(i for i in range(tab[4], tab[4]+tab[5], 16)
                  if b[i+12] & 15 == 1 and struct.unpack_from("<H", b, i+14)[0]
                  and struct.unpack_from("<I", b, i+8)[0] > 0)
    struct.pack_into("<II", b, symbol+4, 0x801c, 1)
    yield "phoff-owner", b


def replay(sdk, native, lower, work, vm_output=None, projected=False):
    bound = json.loads((HERE/"bindings.json").read_text())
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk)+":"+os.environ["PATH"])
    lean = [sdk/"lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
    for name, hashes in bound["modules"].items():
        module = Path(*name.split("."))
        src = work/module.with_suffix(".lean")
        src.parent.mkdir(exist_ok=True)
        src.write_bytes(original("editor/"+src.relative_to(work).as_posix()))
        assert digest(src) == hashes["source"]
        if name not in ("Editor.Interpreter", "Main"):
            donor = lower/module.with_suffix(".olean")
            assert digest(donor) == hashes["olean"], name
            shutil.copyfile(donor, src.with_suffix(".olean"))
    subprocess.run(["patch", "-s", "-p1", "-i", HERE/"interpreter.patch"], cwd=work, check=True)
    changed = bound["rebound"]
    script = HERE/"Case.lean"
    if projected:
        product = HERE/"projected"
        for source in ("Projection.lean", "Placed.lean"):
            shutil.copyfile(product/source, work/source)
        shutil.copyfile(script, work/"Case.lean")
        for patch in ("reader.patch", "driver.patch"):
            subprocess.run(["patch", "-s", "-p1", "-i", product/patch], cwd=work, check=True)
        script = work/"Joint.lean"
        (work/"Case.lean").rename(script)
        changed = bound["projected_rebound"]
    for n in changed:
        (work/(n+".olean")).unlink(missing_ok=True)
        subprocess.run([*lean, "-o", n+".olean", n+".lean"], cwd=work, env=env, check=True)
        assert digest(work/(n+".olean")) == changed[n], n
    command = [native]
    if vm_output:
        assert digest(vm_output) == "90deade586c716bb8f065219b5872eab7975e7a0ba4aa57409285756d59b1444"
        foreign = work/"output.c"
        foreign.write_bytes(original("editor/Editor/output.c"))
        lib = work/"publication.so"
        subprocess.run(["cc", "-fPIC", "-shared", "-I"+str(sdk.parent/"include"), foreign, vm_output, "-o", lib], check=True)
        command = [*lean, "--load-dynlib="+str(lib), "--run", work/"Main.lean"]
    else:
        assert digest(native) == bound["ordinary_native"]
    for label, raw in inputs():
        src, dest = work/"original", work/"issued"
        src.write_bytes(raw)
        dest.write_bytes(b"sentinel")
        p = subprocess.run([*command, *ROUTE, "--output", dest, src], env=env, cwd=work, capture_output=True)
        if label == "phoff-owner":
            assert p.returncode and p.stderr == b"patchelf: pool placement changes observed storage\n"
            assert dest.read_bytes() == b"sentinel"
            continue
        assert p.returncode == 0, p.stderr
        assert digest(dest) == bound["outputs"][label]
        msg = subprocess.check_output([*lean, "--run", script, src, dest, ROUTE[3], ROUTE[5]],
                                      cwd=work, env=env, text=True).strip()
        assert msg == bound["case"], (label, msg)
    if projected:
        audit = subprocess.check_output([*lean, HERE/"projected/Audit.lean"], cwd=work, env=env, text=True)
        assert audit == (HERE/"projected/audit.log").read_text()
    for mod in (("Placed", "Main") if projected else ("Editor.Interpreter", "Main")):
        subprocess.run([sdk/"leanchecker", "--fresh", mod], cwd=work, env=env, check=True)
    print("Two fresh kernels, three matching registered interpreter windows and one earlier placement refusal.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
    ap.add_argument("native", type=Path, help="ordinary compact executable built at da16ea577")
    ap.add_argument("lower", type=Path, help="da16ea577 .lake/build/lib/lean")
    ap.add_argument("--vm-output", type=Path, help="digest-bound Lake-generated Editor/Output.c for normal Main in VM")
    ap.add_argument("--projected", action="store_true", help="derive relocated interpreter elections from the original scheduled ranges")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="armhf-interpreter-window-") as tmp:
        replay(args.sdk.resolve(), args.native.resolve(), args.lower.resolve(), Path(tmp), args.vm_output.resolve() if args.vm_output else None, args.projected)
