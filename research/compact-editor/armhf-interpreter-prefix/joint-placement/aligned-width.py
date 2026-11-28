"""Compare choosing the shortest padding before and after qualifying the same MIPSel placements.

Run with Lean on PATH and the paired research module directory as the argument.
The optional --interpreter accepts another 26-byte pathname, e.g. a real guest loader alias.
"""
import argparse
import os
import runpy
import shutil
import struct
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PACKAGE = runpy.run_path(str(HERE / "interpreter-after-pool.py"))

CHECK = '''import ElfPairExtent
open ElfPairExtent Editor
def main (args : List String) : IO Unit := do
  let [file,dest,arg,path] := args | throw (IO.userError "file dest interpreter path")
  let src ← IO.FS.readBinFile file
  let interp := arg.toUTF8
  let path := path.toUTF8
  let some s := acquire src path interp | throw (IO.userError "original readers")
  let indices := List.range s.original.root.programs.size
  let atPad := fun (c : Extent) pad => indices.findSome? fun i =>
    (offer src path interp s c none i pad).bind (qualify src s)
  let old := (choices src s (interp.size+1)).findSome? fun c => atPad c c.added
  if (directory? src s).isSome || old.isSome then throw (IO.userError "old placement unexpectedly qualified")
  unless (atPad ⟨525,0⟩ 219).isSome do throw (IO.userError "same-width earlier terminator refused")
  let some b := build? src path interp | throw (IO.userError "ordinary placement failed")
  IO.FS.writeBinFile dest (Header.emit src b.writes)
'''


def source(dest):
    PACKAGE["declared_object"](PACKAGE["FIXTURES"] / "no-rpath-mipsel", dest, 100, 1)
    raw, _, _, shoff, stride, _, rows = PACKAGE["sections"]["table"](dest)
    data = bytearray(raw)
    symbols = rows[".symtab"][1]
    second = next(at for at in range(symbols[4], symbols[4] + symbols[5], symbols[9]) if data[at + 12] == 4)
    struct.pack_into("<IIBBH", data, second + 4, 0x400000 + 28, 4, 1, 0, 0xfff1)
    idx, tail = rows[".strtab"]
    assert tail[4] == 7616 and tail[8] == 1
    struct.pack_into("<I", data, shoff + idx * stride + 32, 16)
    assert sha256(data).hexdigest() == "eac53a04340f01a0b8d484029eabf7a0ca94a732fdd1499814eb8aa564a3bdec"
    dest.write_bytes(data)


def replay(args, work):
    root = PACKAGE["ROOT"]
    src, out = work / "original", work / "published"
    source(src)
    assert len(args.interpreter.encode()) == 26
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [work, root / "theory/.lake/build/lib/lean",
                                                root / "editor/.lake/build/lib/lean", env.get("LEAN_PATH", "")]))
    shutil.copyfile(args.module / "ElfPairExtent.lean", work / "ElfPairExtent.lean")
    (work / "Check.lean").write_text(CHECK)
    def run(*cmd):
        return subprocess.run(cmd, cwd=work, env=env, check=True, capture_output=True).stdout
    run("lean", "-o", "ElfPairExtent.olean", "ElfPairExtent.lean")
    run("lean", "--run", "Check.lean", src, out, args.interpreter, PACKAGE["RUNPATH"].decode())
    data, _, _, _, _, _, rows = PACKAGE["sections"]["table"](out)
    _, tail = rows[".strtab"]
    assert tail[4] % tail[8] == 0 and tail[8] == 16
    assert data[28:32] == (52).to_bytes(4, "little") and data[100] == 13
    pos, size = rows[".interp"][1][4:6]
    assert data[pos:pos + size] == args.interpreter.encode() + b"\0"
    phoff, = struct.unpack_from("<I", data, 28)
    phsize, phcount = struct.unpack_from("<HH", data, 42)
    programs = (struct.unpack_from("<8I", data, phoff + i * phsize) for i in range(phcount))
    elected = next(ph for ph in programs if ph[0] == 3)
    at, length = elected[1], elected[4]
    nominal = data[at:at + length]
    assert nominal[-1] == 0 and nominal.split(b"\0", 1)[0] == args.interpreter.encode()
    assert run(root / "theory/.lake/build/bin/patchelf-theory", "--print-rpath", out) == PACKAGE["RUNPATH"] + b"\n"
    print(f"Original capacity verified, shortest padding refused, ordinary pair published {len(data)} bytes. "
          f"PT_INTERP size {length}, original low size byte {data[100]}, final .strtab offset {tail[4]}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path, help="directory containing the paired ElfPairExtent.lean")
    parser.add_argument("--interpreter", default=PACKAGE["INTERP"].decode())
    with TemporaryDirectory(prefix="elf-aligned-width-") as temp:
        replay(parser.parse_args(), Path(temp))
