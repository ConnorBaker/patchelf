"""Replay the ascending GNU hash constructor inside its original section, on AArch64.

Pass the selected patchelf-theory and rc2 lean executables. This is a bounded research
entry. The following SET uses the selected public command.
"""
import argparse
import ctypes
import hashlib
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
WORLD = runpy.run_path(str(HERE.with_name("ordinal-version-worlds.py")))
PAGES = [4096, 8192, 16384, 32768, 65536]
SELECTED = "329904b57"


def symbols(b):
    ph, sh = WORLD["directories"](b)
    dyn = next(p for p in ph if p[0] == 2)
    gh = next(s for s in sh if s[1] == 0x6ffffff6)
    sym = sh[gh[6]]
    pool = sh[sym[6]]
    tag, = (i for i in range(dyn[2],dyn[2]+dyn[5],16)
            if struct.unpack_from("<Q", b, i)[0] == 0x6ffffef5)
    names = [pool[4]+struct.unpack_from("<I", b, j)[0] for j in range(sym[4],sym[4]+sym[5],24)]
    return ph, sh, dyn, gh, sym, tag+8, names


def proposal(b, mode):
    _, _, _, _, sym, _, names = symbols(b)
    out = bytearray(b)
    if mode == "swap":
        a, c = (sym[4]+24*names.index(next(n for n in names if b[n:b.index(0,n)] == key)) for key in [b"V1", b"V2"])
        out[a:a+4], out[c:c+4] = b[c:c+4], b[a:a+4]
    else:
        a, = (n for n in names if b[n:b.index(0,n)] == b"api")
        out[a:a+3] = b"zip"
    return out


def held_original(b, neighbor):
    ph, sh, dyn, _, _, ptr, _ = symbols(b)
    # Give a local static symbol a one-byte object inside its unchanged .dynamic.
    symtab, = (s for s in sh if s[1] == 2)
    strings = sh[symtab[6]]
    row, = (j for j in range(symtab[4],symtab[4]+symtab[5],24)
            if b[strings[4]+struct.unpack_from("<I",b,j)[0]:][:3] == b"$d\0")
    owner, = (i for i,s in enumerate(sh) if s[1] == 6)
    va = dyn[3] + ptr - dyn[2] + neighbor
    out = bytearray(b)
    struct.pack_into("<BBHQQ", out, row+4, 1, 0, owner, va, 1)
    return out, va


def mapped(b, va, size):
    ph, _ = WORLD["directories"](b)
    for world in PAGES:
        data = bytearray()
        for addr in range(va,va+size):
            owner = next(p for p in reversed(ph) if p[0] == 1 and p[6] and
                         p[3]//world <= addr//world <= (p[3]+p[6]-1)//world)
            origin = owner[2]//world*world + addr - owner[3]//world*world
            data.append(b[origin])
        yield bytes(data)


def fresh(src, out, mode):
    before = symbols(src)
    ph, sh, _, hashrow, _, ptr, names = symbols(out)
    assert hashrow[4] + hashrow[5] == before[3][4] + before[3][5]
    assert (hashrow[3],hashrow[4],hashrow[5]) == (504,504,44)
    assert struct.unpack_from("<Q",out,ptr)[0] == hashrow[3]
    assert all(v == out[504:548] for v in mapped(out,hashrow[3],44))
    note, = (p for p in ph if p[0] == 4)
    held = src[note[2]:note[2]+note[5]]
    assert len(held) == 41 and held == out[note[2]:note[2]+note[5]]
    assert all(v == held for v in mapped(out,note[3],note[6]))
    # STT_SECTION's index and relative offset follow its declared owner.
    static, = (s for s in sh if s[1] == 2)
    i = sh.index(hashrow)
    anchor, = (j for j in range(static[4],static[4]+static[5],24)
               if out[j+4]%16 == 3 and struct.unpack_from("<H",out,j+6)[0] == i)
    assert struct.unpack_from("<Q",out,anchor+8)[0] == hashrow[3]
    assert struct.unpack_from("<Q",src,anchor+8)[0] == before[3][3]
    named, worlds = WORLD["versions"](src)
    assert WORLD["versions"](out) == (named,worlds)
    assert int.from_bytes(named[2:4],"little") == 15
    assert [int.from_bytes(w[2:4],"little") for w in worlds] == [15,15,29,29,29]
    assert [out[n:out.index(0,n)] for n in names] == (
        [b"",b"zip",b"extra",b"V1",b"V2"] if mode == "zip" else [b"",b"api",b"extra",b"V2",b"V1"])


def watched(file, va):
    image = ctypes.CDLL(str(Path(file).resolve()))
    ld = ctypes.CDLL(None)
    linkmap = ctypes.c_void_p()
    assert ld.dlinfo(ctypes.c_void_p(image._handle), 2, ctypes.byref(linkmap)) == 0
    return ctypes.c_ubyte.from_address(ctypes.c_size_t.from_address(linkmap.value).value + va).value


def run(work, selected, lean):
    runpy.run_path(str(WORLD["FIXTURE"]))["main"](work, [], worlds=True)
    subprocess.run([selected,"--set-rpath","$ORIGIN/new","--output","split-final","split-distinct"], check=True)
    linked = Path("split-final").read_bytes()
    ph, _ = WORLD["directories"](linked)
    copy = max(p[2]+p[5] for p in ph if p[0] == 1) + 32
    original = bytes(WORLD["note_source"](linked,1,copy)[0])
    assert hashlib.sha256(original).hexdigest() == "ae0acacfc9088ff01685dc43c358ac17264ea3bad403cea607a1e65ca303e7e3"
    text = subprocess.check_output(["git","-C",ROOT,"show",SELECTED+":editor/Editor/SymbolHash.lean"], text=True)
    rule = "guard (heads[key]! == 0)"
    assert text.count(rule) == 1
    Path("Ascending.lean").write_text(text.replace("Editor.SymbolHash","Editor.AscendingHash")
                                     .replace(rule,"guard (prev == buckets || prev < key)"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work,ROOT/"theory/.lake/build/lib/lean",
                                                               ROOT/"editor/.lake/build/lib/lean"])))
    subprocess.run([lean,"-DwarningAsError=true","-o","Ascending.olean","Ascending.lean"], env=env, check=True)
    Path("zip-peer.so").write_bytes(proposal(Path("consumer.so").read_bytes(),"zip"))
    for mode, neighbor in [("zip",None),("swap",None),("zip",0),("zip",1)]:
        src, va = (original,None) if neighbor is None else held_original(original,neighbor)
        Path("input").write_bytes(src)
        Path("names").write_bytes(proposal(src,mode))
        WORLD["run_guest"](Path("input"),Path("consumer.so"),"api")
        def watch(f, address):
            return int(subprocess.check_output([sys.executable,"-B",HERE,"--watch",f,str(address)]))
        if va is not None:
            assert watch("input", va) == (240 if neighbor == 0 else 1)
        out = Path("output")
        out.write_bytes(b"sentinel")
        cmd = [lean,"-DwarningAsError=true","--run",HERE.with_name("GNUWithin.lean"),"input","names",out]
        p = subprocess.run(cmd,env=env,capture_output=True)
        if neighbor == 0:
            assert p.returncode != 0 and b"original byte subscriber" in p.stderr and out.read_bytes() == b"sentinel"
            continue
        assert p.returncode == 0, p.stderr
        fresh(src,out.read_bytes(),mode)
        WORLD["run_guest"](out,Path("zip-peer.so" if mode == "zip" else "consumer.so"),"zip" if mode == "zip" else "api")
        if mode == "zip":
            WORLD["run_guest"](out,Path("consumer.so"),"zip",success=False)
        if va is not None:
            assert watch(str(out), va) == 1
        if neighbor is None:
            _, low = held_original(src,0)
            assert (watch("input",low),watch(str(out),low)) == (240,248)
            following = Path("following")
            assert WORLD["edit"](selected,out,following,"--print-rpath","--set-rpath","$ORIGIN/old") == b"$ORIGIN/new\n"
            assert subprocess.check_output([selected,"--print-rpath",following]) == b"$ORIGIN/old\n"
            fresh(src,following.read_bytes(),mode)
            WORLD["run_guest"](following,Path("zip-peer.so" if mode == "zip" else "consumer.so"),"zip" if mode == "zip" else "api")
        print(mode,neighbor,hashlib.sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    if sys.argv[1] == "--watch":
        print(watched(sys.argv[2],int(sys.argv[3])))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("selected",type=Path)
        parser.add_argument("lean",type=Path)
        a = parser.parse_args()
        with tempfile.TemporaryDirectory(prefix="elf-gnu-window-") as work:
            run(Path(work),a.selected.resolve(),a.lean.resolve())
