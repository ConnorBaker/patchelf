"""Compare first section selection, the Lean reader and process lookup on GNU ELF64 LE."""
from pathlib import Path
import os
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "editor/tests"))
from comparison import sections

def lookup(file):
    probe = """import ctypes, sys
lib = ctypes.CDLL(sys.argv[1])
for name in ('existing_symbol', 'fresh_symbol'):
    fn = getattr(lib, name, None)
    if fn: print(name, fn())
"""
    return subprocess.check_output([sys.executable, "-c", probe, file], text=True).strip()

reference, compact, library = (Path(p).resolve() for p in sys.argv[1:])
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    full, empty, alias = [work / (s + ".so") for s in ("full", "empty", "duplicate")]
    subprocess.run(["cc", "-fuse-ld=bfd", "-fPIC", "-shared", "-Wl,--hash-style=gnu,--build-id=sha1",
                    "-xc", "-", "-o", full], input=b"int existing_symbol(void){return 37;}", check=True)
    raw = full.read_bytes()
    shoff, stride, rows = sections(raw)
    table = next(row for row in rows if row[1] == 0x6ffffff6)
    buckets, _, bloom, _ = struct.unpack_from("<4I", raw, table[4])
    heads = table[4] + 16 + 8*bloom
    changed = bytearray(raw)
    changed[heads:heads+4*buckets] = bytes(4*buckets)
    empty.write_bytes(changed)
    dynsym = next(i for i, row in enumerate(rows) if row[1] == 11)
    note = next(i for i, row in enumerate(rows[:dynsym]) if row[1] == 7)
    changed = bytearray(raw)
    struct.pack_into("<I", changed, shoff+stride*note, rows[dynsym][0])
    struct.pack_into("<Q", changed, shoff+stride*note+32, 0)
    alias.write_bytes(changed)
    assert [lookup(p) for p in (full, empty, alias)] == ["existing_symbol 37", "", "existing_symbol 37"]
    probe = Path(__file__).with_name("ReadPair.lean")
    env = dict(os.environ, LEAN_PATH=str(library))
    reading = subprocess.check_output(["lean", "--run", probe, full, empty, alias], env=env, text=True).strip()
    print(reading, flush=True)
    assert reading == "same reading false, accepts earlier named owner false"
    names, out = work / "names", work / "out.so"
    names.write_text("existing_symbol fresh_symbol\n")
    for tool in (reference, compact):
        for source in (full, alias):
            out.write_bytes(b"sentinel")
            cmd = [tool, "--rename-dynamic-symbols", names, "--output", out, source]
            done = subprocess.run(cmd, capture_output=True)
            if source == alias and tool == compact:
                assert done.returncode == 1 and out.read_bytes() == b"sentinel", done
            else:
                assert done.returncode == 0, done
                assert lookup(out) == ("fresh_symbol 37" if source == full else "existing_symbol 37")
