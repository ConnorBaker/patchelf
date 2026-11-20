"""Run on native Linux AArch64 with a new work directory and two editor paths."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

work, lean, cpp = (Path(s).resolve() for s in sys.argv[1:])
work.mkdir()
(work / "pkg").mkdir()
provider = "libfirstflags.so"
(work / "provider.c").write_text("int package_value(void) { return 73; }\n")
(work / "client.c").write_text('__attribute__((visibility("hidden"))) int marker(void) { return 17; }\n')


def run(*args):
    p = subprocess.run(args, capture_output=True, text=True, check=False)
    return [p.returncode, p.stdout.strip(), p.stderr.strip().replace(str(work), "WORK")]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dynamic_rows(buf):
    phoff = struct.unpack_from("<Q", buf, 32)[0]
    entsize, count = struct.unpack_from("<HH", buf, 54)
    programs = [struct.unpack_from("<II6Q", buf, phoff + i * entsize) for i in range(count)]
    [dynamic] = [p for p in programs if p[0] == 2]
    rows = []
    for offset in range(dynamic[2], dynamic[2] + dynamic[5], 16):
        tag, val = struct.unpack_from("<QQ", buf, offset)
        if tag == 0:
            return rows
        rows.append((offset, tag, val))
    raise ValueError("unterminated PT_DYNAMIC")


assert run("cc", "-nostdlib", "-shared", "-fPIC", work / "provider.c", "-o", work / "pkg" / provider)[0] == 0
load = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.package_value() if len(sys.argv)>2 else 'opened')"
report = {"binaries": {"lean": sha(lean), "cpp": sha(cpp)}, "cases": {}}
for label, flags in [("plain", []), ("now", ["-Wl,-z,now"]), ("origin", ["-Wl,-z,origin"]), ("symbolic", ["-Wl,-Bsymbolic"])]:
    src = work / label
    assert run("cc", "-fPIC", "-shared", "-nostdlib", "-Wl,-s,--hash-style=both", *flags, work / "client.c", "-o", src)[0] == 0
    buf = bytearray(src.read_bytes())
    rows = dynamic_rows(buf)
    for offset, tag, val in rows:
        if tag == 10:
            assert val == 1
            struct.pack_into("<Q", buf, offset + 8, 0)
    rows = [[tag, val] for _, tag, val in rows]
    assert sum(tag == 10 for tag, _ in rows) == 1
    src.write_bytes(buf)
    record = {"source": sha(src), "original_live_rows_before_zeroing_strsz": rows, "open": run(sys.executable, "-c", load, src)}
    assert record["open"][:2] == [0, "opened"]
    for name, exe in [("lean", lean), ("cpp", cpp)]:
        out = work / (label + "-" + name)
        out.write_bytes(b"SENTINEL")
        attempt = run(exe, "--set-rpath", "$ORIGIN/pkg", "--output", out, src)
        result = {"set": attempt}
        if attempt[0] == 0:
            observed = [[tag, val] for _, tag, val in dynamic_rows(out.read_bytes()) if tag in (16, 30, 0x6ffffffb)]
            assert observed == [r for r in rows if r[0] in (16, 30, 0x6ffffffb)]
            result["ordered_flags"] = observed
            linked = out.with_suffix(".linked")
            assert run(cpp, "--add-needed", provider, "--output", linked, out)[0] == 0
            result["provider"] = run(sys.executable, "-c", load, linked, "call")
            assert result["provider"][:2] == [0, "73"]
        else:
            assert out.read_bytes() == b"SENTINEL"
        record[name] = result
    report["cases"][label] = record
print(json.dumps(report, indent=2))
