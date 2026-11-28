"""Run on AArch64 Linux from the candidate's Lean environment with EXPECTED LEAN [FLAGS]."""
import ctypes
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


DRIVER = r'''import ElfTheory.Addition
open ElfTheory Editor.Header

def check (src : ByteArray) (want : Nat) (extra : Bool) : Option ByteArray := do
  let which := Addition.Selection.runpath
  let target := "XXXX".toUTF8
  let o ← Removal.original? src
  let held ← Removal.protected? src o.root o.rows o.rows false
  let word := which.word o 0
  guard (NeededRead.values o.rows 29 == [1] && !(Addition.direct? src target false).isSome)
  let fits i := Addition.wordFits src held o.root.f word i
  let pub := Addition.setPath? src target
  if extra then
    guard (!fits 7 && !fits 12 && pub.isNone)
    return src
  let first ← Addition.assign src held o.root.f (which.word o) o.tables 0 [Sum.inr target]
  guard (fits 7 && fits 12 && first.val == [12])
  let out ← pub
  let f ← Removal.original? out
  guard (NeededRead.values f.rows 29 == [want] && f.tables.all (fun t =>
    Indirect.spelling t 7 == some target && Indirect.spelling t 12 == some target))
  let p ← Addition.prepare? src [target] which
  let ws := p.input.writes ++ [o.root.f.putWord word 0 12]
  let fixed := emit src ws
  let g ← Removal.original? fixed
  let seen ← Addition.enrolled? o g.rows ws false true true
  let before ← which.read o
  guard (out == p.rows.output && fixed.size == src.size && NeededRead.values g.rows 29 == [12] &&
    Removal.roleNames 29 g.tables g.rows == some (before.map (which.replace [target])) &&
    which.pathFrame o g.tables g.rows && g.lines == o.lines && g.root.named.file == o.root.named.file &&
    g.root.runtime.va == o.root.runtime.va && LoadMapping.agrees o.root.programs g.root.programs &&
    preserves src seen ws && seen.all (fun a => a.bytes fixed == a.bytes src))
  return out

def main (args : List String) : IO Unit := do
  let [dir,expected] := args | throw (IO.userError "expected fixture directory and index")
  for (name,held) in [("original",false),("operand",true)] do
    let src ← IO.FS.readBinFile (dir++"/"++name++".so")
    let some out := check src expected.toNat! held | throw (IO.userError ("failed "++name))
    unless held do IO.FS.writeBinFile (dir++"/out.so") out
'''


def fixture(directory):
    (directory / "held.c").write_text("unsigned char witness=1;\n"
        "static unsigned char __attribute__((used)) local_hold=1;\nint XXXX(void) { return 73; }\n")
    subprocess.run(["cc", "-shared", "-nostdlib", "-fPIC", "-Wl,--build-id=none,-rpath,OLDRUNPATH",
                    "-o", "initial.so", "held.c"], check=True, cwd=directory)
    raw = (directory / "initial.so").read_bytes()
    section = struct.Struct("<IIQQQQIIQQ")
    offset, = struct.unpack_from("<Q", raw, 40)
    count, = struct.unpack_from("<H", raw, 60)
    rows = [section.unpack_from(raw, offset + i*section.size) for i in range(count)]
    pool_index = next(s[6] for s in rows if s[1] == 11)
    dyidx = next(i for i, s in enumerate(rows) if s[1] == 6)
    pool, dyn = rows[pool_index], rows[dyidx]
    words = b"\0OLDRUNPATH\0XXXX\0witness\0"
    assert len(words) == pool[5]
    for filename, extra in [("original.so", False), ("operand.so", True)]:
        data = bytearray(raw)
        for row in rows:
            if row[1] not in (2, 11):
                continue
            for p in range(row[4], row[4]+row[5], row[9]):
                i, = struct.unpack_from("<I", raw, p)
                j = rows[row[6]][4]+i
                name = raw[j:raw.index(0, j)]
                if row[1] == 11 and name:
                    struct.pack_into("<I", data, p, words.index(name+b"\0"))
                if name == b"local_hold":
                    struct.pack_into("<HQQ", data, p+6, pool_index, pool[3]+1, 1)
                if extra and name == b"witness":
                    struct.pack_into("<HQQ", data, p+6, dyidx, dyn[3]+8, 1)
                if name == b"XXXX":
                    target, = struct.unpack_from("<Q", raw, p+8)
        assert struct.unpack_from("<Q", raw, dyn[4])[0] == 29
        struct.pack_into("<Q", data, dyn[4]+8, 1)
        data[pool[4]:pool[4]+pool[5]] = words
        (directory / filename).write_bytes(data)
    return pool[3]+1, dyn[3]+8, target


def main():
    expected = int(sys.argv[1])
    assert expected in (7, 12)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        held, operand, target = fixture(root)
        driver = root / "Election.lean"
        driver.write_text(DRIVER)
        subprocess.run([*sys.argv[2:], "-DwarningAsError=true", "--run", driver, root,
                        str(expected)], check=True)
        for file, index in [("original.so", 1), ("out.so", expected)]:
            lib = ctypes.CDLL(str(root / file))
            base = ctypes.cast(lib.XXXX, ctypes.c_void_p).value-target
            assert lib.XXXX() == 73 and ctypes.c_ubyte.from_address(base+held).value == ord("O")
            assert ctypes.c_ubyte.from_address(base+operand).value == index
        print(f"original operand 1, first choice 12, published {expected}; held operand refused")


if __name__ == "__main__":
    main()
