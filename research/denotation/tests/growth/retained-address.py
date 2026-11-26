"""Replay the same original exported data address after two dependency replacements.

Run with the theory built, its Lean SDK on PATH, and --mathlib PATH.
"""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
growth = runpy.run_path(str(HERE / "needed-prefix.py"))
from needed_wire import ENV, OLD, fixture, run, tags
from replacement_command import COMMAND, alias_case, call_alias, upstream


def requester(root):
    src = root / "input.so"
    run("cc", "-shared", "-fPIC", "-nostdlib", "-Wl,--hash-style=both,--build-id=none,-rpath,$ORIGIN",
        "-x", "c", "-", "-L"+str(root), "-lold", "-o", src,
        input=b'extern int answer(void); char observed[10]="first"; int call(void){return answer();} int first(void){return observed[0];}')
    raw = bytearray(src.read_bytes())
    segments, sections = growth["rows"](raw)
    fields, _, _, section, _, pool = growth["roots"](raw, segments, sections)
    index, = [val for tag,val,_ in fields if tag == 1]
    assert pool[index:index+10] == OLD+b"\0"
    va = tags(src)[1]+index
    section_index, = [i for i,(offset,_) in enumerate(sections) if offset == section]
    changed = 0
    for _,symbols in sections:
        if symbols[1] not in (2, 11):
            continue
        names = sections[symbols[6]][1]
        for row in range(symbols[4], symbols[4]+symbols[5], symbols[9]):
            name, info, _, _, _, size = struct.unpack_from("<IBBHQQ", raw, row)
            if growth["spelling"](raw, names[4]+name) == b"observed":
                assert info == 0x11 and size == 10
                struct.pack_into("<HQ", raw, row+6, section_index, va)
                changed += 1
    assert changed == 2
    src.write_bytes(raw)
    return src, va


# dladdr supplies the DSO's load base independently of either data address.
LOAD_BASE = """
import ctypes as c, sys
library = c.CDLL(sys.argv[1])
info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(library.call, c.c_void_p), c.byref(info))
base = info[1]
"""


def live(file, original_va):
    reader = LOAD_BASE + """
pointer = c.addressof(c.c_char.in_dll(library, "observed"))
print(library.call(), library.first(), pointer-base, c.string_at(pointer,10).hex(),
      c.string_at(base+int(sys.argv[2]),10).hex())
"""
    call, first, va, export, fixed = run(sys.executable, "-c", reader, file, str(original_va)).stdout.split()
    return int(call), int(first), int(va), bytes.fromhex(export.decode()), bytes.fromhex(fixed.decode())


def compact_tail(root):
    src = alias_case(root, "old.so")
    raw = bytearray(src.read_bytes())
    segments, sections = growth["rows"](raw)
    fields, ptr, size, section, _, pool = growth["roots"](raw, segments, sections)
    header, first = next((i,p) for i,p in segments if p[0] == 1)
    pos, va = first[2]+first[5], first[3]+first[5]
    new = pool+b"box\0"
    assert first[5] == first[6] and va+len(new) < 4096 and raw[pos:pos+len(new)] == bytes(len(new))
    raw[pos:pos+len(new)] = new
    struct.pack_into("<QQ", raw, header+32, first[5]+len(new), first[6]+len(new))
    struct.pack_into("<Q", raw, ptr, va)
    struct.pack_into("<Q", raw, size, len(new))
    struct.pack_into("<QQQ", raw, section+16, va, pos, len(new))
    for tag,idx,word in fields:
        if tag == 1:
            assert growth["spelling"](pool, idx) == OLD
            struct.pack_into("<Q", raw, word, len(pool))
    out = root/"within-file.so"
    out.write_bytes(raw)
    actual = growth["roots"](raw, *growth["rows"](raw))[-1]
    assert all(growth["spelling"](pool,i) == growth["spelling"](actual,i) for i in range(len(pool)))
    assert len(raw) == src.stat().st_size
    byte = LOAD_BASE + 'print(c.c_uint8.from_address(base+int(sys.argv[2])).value)'
    for file, call, expected in [(src, 31, 0), (out, 79, ord("c"))]:
        assert call_alias(file, "old.so") == (call,46)
        value = int(run(sys.executable, "-c", byte, file, str(va+1)).stdout)
        assert value == expected
        print(file.name, file.stat().st_size, "DT_STRTAB", tags(file)[1], "fixed VA", va+1, "value", value, flush=True)


def check(work, mathlib):
    env = growth["archive_environment"](work, mathlib)
    root, *_ = fixture(work, "A")
    (root/"box").write_bytes((root/"libnew.so").read_bytes())
    src, va = requester(root)
    original = src.read_bytes()
    archive, cpp = root/"archive.so", root/"upstream.so"
    archive.write_bytes(b"previous publication")
    result = subprocess.run([COMMAND, "--replace-needed", OLD, "box", "--output", archive, src], env=ENV, capture_output=True)
    assert result.returncode and not result.stdout and archive.read_bytes() == b"previous publication"
    subprocess.run(["lean", "--run", HERE/"NeededFromGrowth.lean", src, archive, OLD, "box"], env=env, check=True)
    run(upstream(work), "--replace-needed", OLD, "box", "--output", cpp, src)
    assert src.read_bytes() == original
    for file, call, expected in [(src, 31, OLD+b"\0"), (archive, 79, OLD+b"\0"), (cpp, 79, b"Z"*10)]:
        observation = live(file, va)
        assert tags(file)[0] == ([OLD] if file == src else [b"box"])
        assert observation == (call, expected[0], va, expected, expected), (file, observation)
        print(file.name, file.stat().st_size, "DT_STRTAB", tags(file)[1], observation, flush=True)
    subprocess.run(["lean", "--run", HERE/"RetainedAddress.lean", src, archive, cpp], env=env, check=True)
    compact_tail(root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    with TemporaryDirectory(prefix="elf-retained-address-") as tmp:
        check(Path(tmp), parser.parse_args().mathlib.resolve())
