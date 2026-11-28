"""Replay the one-assignment constructor and compare its files with the selected public command."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import runpy
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "theory/tests"))
import first_runpath as first
import table_extent as extent

gap = runpy.run_path(str(HERE / "pool-gap-next.py"))
common = gap["common"]



def operand_cases(work, tool, trial, new):
    def compare(source, byte, public_index, trial_index, versioned):
        raw = bytearray(source.read_bytes())
        fields = common["roots"](raw)[0]
        old, pos = next((i,p) for k,i,p in fields if k == 1)
        sections = gap["rows"](raw)[1]
        dyn_index, dyn = next((i,s) for i,(_,s) in enumerate(sections) if s[1] == 6)
        va = dyn[3] + pos - dyn[4] + (byte or 0)
        if byte is not None:
            symbols = next(s for _,s in sections if s[1] == 2)
            at = next(i+4 for i in range(symbols[4],symbols[4]+symbols[5],symbols[9]) if raw[i+4] == 4)
            struct.pack_into("<BBHQQ",raw,at,1,0,dyn_index,va,1)  # local, one-byte STT_OBJECT in .dynamic
        src = source.with_name(f"{source.stem}-byte-{byte}.so")
        src.write_bytes(raw)
        env = common["ENV"] | {"LD_LIBRARY_PATH":str(src.parent)}
        def observe(file, provider, index):
            assert gap["observe"](file,va,env)[1] == (provider,46,(index >> (8*(byte or 0))) % 256)
            refs = common["run"]("readelf","-VW",file).stdout
            if versioned:
                assert b"PACKAGE_1" in refs and b"File: " + (b"libold.so " if provider == 31 else b"box ") in refs
            else:
                assert b"No version information" in refs
        assert old == 15
        observe(src,31,old)
        out = src.with_name("public.so")
        before = b"previous destination"
        out.write_bytes(before)
        result = subprocess.run([tool,*gap["rename"],"--output",out,src],capture_output=True)
        assert result.returncode == int(public_index is None)
        if public_index is None:
            assert out.read_bytes() == before
        candidate = trial(src,"trial.so","-","libold.so",new,accepted=trial_index is not None)
        for f,index in [(out,public_index),(candidate,trial_index)]:
            if index is not None:
                assert [i for k,i,_ in common["roots"](f.read_bytes())[0] if k == 1] == [index]
                observe(f,79,index)
                if byte is not None:
                    assert f.read_bytes()[pos+byte] == raw[pos+byte]
        assert src.read_bytes() == raw

    linked, *_ = extent.fixture(work,"A")
    (linked/"box").write_bytes((linked/"libnew.so").read_bytes())
    for longer in (True, False):
        source = extent.split(linked,longer,False)
        for args in [(None,33,37),(0,None,None),(1,33,37)]:
            compare(source,*args,False)
    g = work/"versioned"
    g.mkdir()
    src = common["build"](g)
    for bound, choices in [(271,[(None,35,275),(0,271,None),(1,35,None)]),
                           (267,[(0,271,271)])]:
        data = src.read_bytes()
        size = len(common["roots"](data)[-1])
        source = gap["gap"]["place"](src,bytes(bound-size)+b"box",932,g/f"split-{bound}.so")
        raw = bytearray(source.read_bytes())
        _,_,width,_,_,pool = common["roots"](raw)
        assert pool[bound:] == b"box\0"
        struct.pack_into("<Q",raw,width,bound)  # the mapped pool ends before the resident spelling
        source.write_bytes(raw)
        for args in choices:
            compare(source,*args,True)


def replay(work, lean, tool, operands=False):
    env = os.environ | {"LEAN_PATH": os.pathsep.join(str(ROOT / p) for p in
                        ["theory/.lake/build/lib/lean", "editor/.lake/build/lib/lean"])}
    def trial(src, name, pathfile="-", old="-", new="-", held=(), accepted=True):
        out = src.parent / name
        out.write_bytes(b"existing output")
        result = subprocess.run([lean, "--run", HERE / "PoolAssignment.lean",
                                 src, out, pathfile, old, new, *map(str, held)], capture_output=True, env=env)
        assert (result.returncode == 0) == accepted, (result.stdout, result.stderr)
        if accepted:
            print(name, result.stdout.decode().strip(), flush=True)
        else:
            assert b"no original assignment" in result.stderr and out.read_bytes() == b"existing output"
        return out

    if operands:
        new = work/"name"
        new.write_bytes(b"box")
        return operand_cases(work,tool,trial,new)

    g, n = work / "gnu", work / "native"
    g.mkdir()
    n.mkdir()
    src = common["build"](g)
    original = first.build(n, first.ZLIB)
    pathfile, new = work / "path", work / "name"
    pathfile.write_bytes(first.RUNPATH.encode())
    new.write_bytes(b"box")
    z = first.ctypes.CDLL(str(first.ZLIB))
    z.zlibVersion.restype = first.ctypes.c_char_p
    standard = first.check(tool, n, original, first.ZLIB, z.zlibVersion().decode(), "selected")
    assert trial(original, "direct", pathfile).read_bytes() == standard.read_bytes()
    pathfile.write_bytes(gap["path"])
    raw = bytearray(src.read_bytes())
    gap["object_at"](raw, 968)
    other = g / "watched.so"
    other.write_bytes(raw)
    for i, (original, seen) in enumerate([(src, 79), (other, 0)]):
        a = trial(original, f"path-{i}", pathfile)
        b = trial(a, f"next-{i}", "-", "libold.so", new)
        c = trial(original, f"combined-{i}", pathfile, "libold.so", new)
        ordinary = common["published"](tool, original, ["--set-rpath",gap["path"], *gap["rename"]], f"public-{i}")
        assert b.read_bytes() == c.read_bytes() == ordinary.read_bytes()
        assert gap["observe"](c,968)[1] == (79,46,seen) and common["live"](c,original,79)
        assert b"File: box " in common["run"]("readelf", "-VW", c).stdout
        held = g / "withheld-provider"
        (g / "box").rename(held)
        try:
            p, _ = gap["observe"](c,968)
            assert p.returncode and b"box: cannot open shared object file" in p.stderr
            assert gap["observe"](a,968)[1] == (31,46,seen)
        finally:
            held.rename(g / "box")
    direct = trial(src, "renamed", "-", "libold.so", new)
    assert direct.read_bytes() == common["published"](tool,src,gap["rename"],"ordinary").read_bytes()
    for i in (0, 1):
        trial(src, f"owner-{i}", "-", "libold.so", new, held=[660+i], accepted=bool(i))
    for byte in (0, 2):
        original = g / f"header-{byte}"
        pos = gap["header_section"](src, original, byte)
        out = trial(original, f"section-{byte}", pathfile, accepted=bool(byte))
        if byte:
            assert out.read_bytes()[pos] == original.read_bytes()[pos] and common["live"](out,original,31)
    separate = work / "extents"
    separate.mkdir()
    root, *_ = extent.fixture(separate,"A")
    (root/"box").write_bytes((root/"libnew.so").read_bytes())
    for longer in (True, False):
        original = extent.split(root,longer,False)
        out = trial(original,f"joined-{longer}","-","libold.so",new)
        public = common["published"](tool,original,gap["rename"],f"public-{longer}")
        assert extent.calls(out,"x",True) == extent.calls(public,"x",True) == (79,46,7)
        read = common["roots"]
        _, _, _, _, _, a = read(out.read_bytes())
        _, _, _, _, _, b = read(public.read_bytes())
        assert a[:37] == b[:37] and a.endswith(b"box\0") and b.endswith(bytes(4))
        assert [i for k,i,_ in read(public.read_bytes())[0] if k == 1] == [33]
        assert [i for k,i,_ in read(out.read_bytes())[0] if k == 1] == [37]
    for arch in ("mips", "mipsel"):
        original = ROOT / "tests/no-rpath-prebuild" / ("no-rpath-" + arch)
        source = g / arch
        source.write_bytes(original.read_bytes())
        common["run"](tool, "--set-rpath", gap["path"], "--output", g / ("selected-" + arch), source)
        trial(source, "narrow-" + arch, pathfile, accepted=False)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--tool", type=Path, default=ROOT / "theory/.lake/build/bin/patchelf-theory")
    p.add_argument("--operand-reads", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory(prefix="elf-pool-assignment-") as d:
        replay(Path(d), args.lean, args.tool.resolve(),args.operand_reads)
