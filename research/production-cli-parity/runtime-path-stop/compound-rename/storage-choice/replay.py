"""Run on native AArch64. Supply the tested editor, Lean executable and an empty work directory."""
import argparse
import runpy
import shutil
import struct
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
fixtures = here.parents[2] / "linked-path-extent-recovery/a2/declared-symbols"
parser = argparse.ArgumentParser(description=__doc__)
for arg in ("editor", "lean", "work"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(exist_ok=True)
assert not any(work.iterdir())
for name in ("fixtures.py", "app.c"):
    shutil.copyfile(fixtures / name, work / name)
asm = (fixtures / "min.s").read_text()
assert asm.count("\nret\n") == 1
(work / "min.s").write_text(asm.replace("\nret\n", "\nmov w0,#42\nret\n"))
runpy.run_path(str(work / "fixtures.py"))["build"](work)
base = bytearray((work / "aligned-same.so").read_bytes())
base.extend(bytes(0x30000 - len(base)))
base[0x20000:] = base[0x10000:0x20000]
ph = struct.unpack_from("<Q", base, 32)[0]
field = ph + 4 * 56 + 8
assert struct.unpack_from("<Q", base, field)[0] == 0x1ff80
sources = []
for name, offset in (("shared", 0x1ff80), ("copied", 0x2ff80)):
    src = work / (name + ".so")
    struct.pack_into("<Q", base, field, offset)
    src.write_bytes(base)
    sources.append(src)
    output = work / (name + "-removed.so")
    subprocess.run([args.editor, "--remove-rpath", "--output", output, src], check=True)
    witness = bytearray(output.read_bytes())
    assert witness[417:422] == b"stub\0"
    witness[417:421] = b"swap"
    out = work / (name + "-witness.so")
    out.write_bytes(witness)
    import json
    for path, requested in ((src, "stub"), (out, "swap")):
        value = subprocess.check_output([sys.executable, here.parent / "callable/lookup.py",
                                         path, "stub", "swap"])
        assert json.loads(value) == {k: 42 if k == requested else None for k in ("stub","swap")}
    assert subprocess.check_output([args.editor, "--print-rpath", out]).strip() == b""
assert sum(x != y for x,y in zip(sources[0].read_bytes(), sources[1].read_bytes())) == 1
actual = subprocess.check_output([args.lean, "--run", here / "Probe.lean", *sources])
assert actual == (here / "observed.txt").read_bytes()
print("Both sources and emitted callable witnesses pass. Exact Lean observations match.")
