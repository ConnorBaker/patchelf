"""Run both Mains on the original i386 package and its single-byte owners."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
SHA = lambda data: hashlib.sha256(data).hexdigest()
PATH_TEXT = "$ORIGIN/libs"
ABI = ["--set-os-abi", "linux"]
SET = ["--set-rpath", PATH_TEXT]

def sources(work):
    src = subprocess.check_output(["git", "-C", HERE, "show",
                                   "2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
    (work / "i386").write_bytes(src)
    base = struct.unpack_from("<I", src, 32)[0]
    size, count = struct.unpack_from("<HH", src, 46)
    for offset in (7, 8):
        data = bytearray(src)
        owner = 27
        header = base + owner * size
        address = 0x8048000 + offset
        struct.pack_into("<IIII", data, header + 4, 8, 2, address, 0)
        struct.pack_into("<I", data, header + 20, 1)
        for index in range(count):
            section = struct.unpack_from("<10I", data, base + index * size)
            if section[1] in (2, 11):
                for row in range(section[4], section[4] + section[5], 16):
                    if struct.unpack_from("<I", data, row + 4)[0] == 0x80484ac:
                        struct.pack_into("<II", data, row + 4, address, 1)
                        struct.pack_into("<H", data, row + 14, owner)
        (work / f"object{offset}").write_bytes(data)

def operations():
    for src in ("i386", "object7", "object8"):
        for mode, extra in [("plain", []), ("forced", ["--force-rpath"])]:
            yield f"{src}-{mode}", ABI + SET + extra, src
    yield "order", SET + ABI, "i386"
    yield "prints", ["--print-os-abi"] + ABI + ["--print-rpath"] + SET, "i386"
    yield "unknown", SET + ["--set-os-abi", "NotAnABI"], "i386"
    yield "empty", ABI + ["--set-rpath", ""], "i386"
    yield "abi-only", ABI, "i386"
    yield "path-only", SET, "i386"
    yield "object7-abi-only", ABI, "object7"

def run(lean, lib, work, argv, source):
    out = work / "out"
    out.write_bytes(b"sentinel")
    out.chmod(0o640)
    before = (work / source).read_bytes()
    exec_args = [lean, "--run", "Driver.lean", *argv, "--output", "out", source]
    env = dict(os.environ, LEAN_PATH=str(lib))
    cmd = subprocess.run(exec_args, cwd=work, env=env, capture_output=True, text=True)
    assert (work / source).read_bytes() == before
    data = out.read_bytes()
    record = dict(sha256=SHA(data), bytes=len(data), sentinel=data == b"sentinel",
                  mode=oct(out.stat().st_mode & 0o777), abi=data[7] if len(data)>8 else None)
    return cmd.returncode, cmd.stdout, cmd.stderr, record

def sections(text):
    return {match[1]:match[2] for match in
            re.finditer(r"^CASE (.+?)\n([\s\S]*?)(?=^CASE |\Z)", text, re.M)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["lean", "base", "selected"]:
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    previous = json.loads((PARENT / "results.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        sources(w)
        (w / "Driver.lean").write_text("import Patchelf.Main\n")
        for phase, lib in [("baseline", args.base.resolve()), ("guarded", args.selected.resolve())]:
            ref = previous[phase]
            stdout, stderr = sections(ref["stdout"]), sections(ref["stderr"])
            for key, argv, src in operations():
                code, printed, error, output = run(args.lean.resolve(), lib, w, argv, src)
                assert (printed + f"STATUS {code}\n", error, output) == (
                    stdout[key], stderr[key], ref["outputs"][key]), (phase, key)
            print(phase, "13 Main results match the prior golden observations")
        # d9e9's counted ASCII ABI and its grouped prefix projection still compose.
        joined = ["--allowed-rpath-prefixes", "@absent", "--set-os-abi", "λ"] + ABI + SET
        selected = args.selected.resolve()
        observed = run(args.lean.resolve(), selected, w, joined, "i386")
        assert observed == run(args.lean.resolve(), selected, w, ABI+SET, "i386")
        assert observed[0] == 0
        print("Joined counted-ABI/literal-prefix Main result matches genuine i386 SET")

if __name__ == "__main__":
    main()
