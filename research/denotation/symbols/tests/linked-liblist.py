"""Compare V3's map file function with deletion of the PoolUses.query validation.

Usage: LEAN_PATH=<matched V3 olean paths> python3 linked-liblist.py V3/theory SDK/bin/lean
"""
import hashlib
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
fixture = runpy.run_path(str(ROOT / "research/compact-editor/rename-lookup/unchanged-index/replay.py"))
SH = fixture["SH"]
GET = struct.unpack_from
PUT = struct.pack_into


def sections(data):
    start, = GET("<Q", data, 40)
    n, = GET("<H", data, 60)
    return [(p, SH.unpack_from(data, p)) for p in range(start, start + n*64, 64)]


def inputs(w):
    fixture["build"](w/"gnu", "gnu")
    original = w/"gnu"/fixture["LIB"]
    (_, addr), (_, spelling), _, _ = fixture["raw_symbol"](original)
    old_index, = GET("<I", original.read_bytes(), addr)  # GNU fixture's first LOAD has VA == offset
    payload = struct.pack("<5I", old_index, 0, 0, 0, 0)
    (w/"entry").write_bytes(payload)
    subprocess.run(["objcopy", "--add-section", ".gnu.liblist="+str(w/"entry"), original, w/"augmented"], check=True)
    b = bytearray((w/"augmented").read_bytes())
    ss = sections(b)
    p, s = next((p,s) for p,s in ss if s[1] == 0x6ffffff7)
    pool = next(s for _,s in ss if s[1] == 11)[6]
    PUT("<Q", b, p+8, 0)
    PUT("<I", b, p+40, pool)
    PUT("<Q", b, p+56, 20)
    (w/"plain").write_bytes(b)
    (sym, addr), (pool, spelling), locals_, _ = fixture["raw_symbol"](w/"plain")
    for label, (owner, va, width) in [("high",(sym,addr+3,1)), ("held",(pool,spelling,4))]:
        x = b.copy()
        PUT("<BBHQQ", x, locals_[0]+4, 1, 0, owner, va, width)
        (w/label).write_bytes(x)
    ph, = GET("<Q", b, 32)
    typ, _, off, va, _, size, extent, _ = GET("<IIQQQQQQ", b, ph)
    assert typ == 1 and size == extent and not any(b[off+size:off+size+20])
    b[off+size:off+size+20] = payload
    PUT("<QQ", b, ph+32, size+20, size+20)
    PUT("<QQQ", b, p+8, 2, va+size, off+size)
    PUT("<Q", b, p+48, 4)
    static = next(r for _,r in ss if r[1] == 2)
    ordinal = ss.index((p,s))
    row = next(k for k in range(static[4], static[4]+static[5], 24)
               if b[k+4] % 16 == 3 and GET("<H", b, k+6)[0] == ordinal)
    PUT("<Q", b, row+8, va+size)
    (w/"mapped").write_bytes(b)
    dyn = next(r for _,r in ss if r[1] == 6)
    end = next(k for k in range(dyn[4], dyn[4]+dyn[5], 16) if GET("<Q", b, k)[0] == 0)
    assert end+48 <= dyn[4]+dyn[5]
    PUT("<4Q", b, end, 0x6ffffef9, va+size, 0x6ffffdf7, 20)
    (w/"tagged").write_bytes(b)
    bad = bytearray((w/"gnu/client.so").read_bytes())
    rel = next(s for _,s in sections(bad) if s[1] == 4)
    dynsym = next(s for _,s in sections(bad) if s[1] == 11)
    PUT("<I", bad, rel[4]+12, dynsym[5]//24)
    (w/"outside").write_bytes(bad)
    return addr, spelling


CHECK = """import ElfTheory.RenamePlacement
open ElfTheory.RenamePlacement
def main (files : List String) : IO Unit := do
  for f in files do
    let src ← IO.FS.readBinFile f
    for k in ["absent","vAb"] do
      if let some (out,_) := publication? src ((∅ : NameMap).insert k.toUTF8 "vBA".toUTF8) then
        IO.FS.writeBinFile (f ++ "-" ++ k) out
"""


def compare(w, theory, lean):
    addr, old_wire = inputs(w)
    (w/"Check.lean").write_text(CHECK)
    files = ["plain", "high", "held", "mapped", "tagged", "outside"]
    args = [lean, "-DwarningAsError=true", "--run", "Check.lean", *files]
    subprocess.run(args, cwd=w, check=True)
    assert all(not (w/(n+"-"+k)).exists() for n in files for k in ("absent","vAb"))
    dst = w/"ElfTheory"
    dst.mkdir()
    for root in os.environ["LEAN_PATH"].split(os.pathsep):
        for f in (Path(root)/"ElfTheory").glob("*"):
            if f.stem.split(".")[0] not in ("OriginalNames","RenamePlacement") and not (dst/f.name).exists():
                (dst/f.name).symlink_to(f.resolve())
    env = dict(os.environ, LEAN_PATH=str(w)+os.pathsep+os.environ["LEAN_PATH"])
    for mod in ["OriginalNames", "RenamePlacement"]:
        code = (theory/"ElfTheory"/(mod+".lean")).read_text()
        if mod == "OriginalNames":
            line = "  let _ ← ((PoolUses.query src.size l).run src).toOption\n"
            assert code.count(line) == 1
            code = code.replace(line, "")
        (dst/(mod+".lean")).write_text(code)
        subprocess.run([lean, "-DwarningAsError=true", "-o", dst/(mod+".olean"), dst/(mod+".lean")],
                       cwd=w, env=env, check=True)
    subprocess.run(args, cwd=w, env=env, check=True)
    for n in files:
        src, out = w/n, w/(n+"-vAb")
        assert (w/(n+"-absent")).read_bytes() == src.read_bytes()
        if n == "outside":
            assert not out.exists()
            continue
        for f, name, expected in [(src,"vAb","vAb"), (out,"vBA","vAb" if n=="held" else "vBA")]:
            library = subprocess.check_output(["readelf", "-AW", f]).splitlines()[-1].split()[1].decode()
            got = fixture["native_lookup"](f.resolve(),name,addr,old_wire)
            assert library == expected and got[:3] == (22,11,22)
            print(f.name, library, got, hashlib.sha256(f.read_bytes()).hexdigest())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        compare(Path(work), Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
