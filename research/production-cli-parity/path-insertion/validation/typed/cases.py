"""Use the same immutable fixtures as the preceding geometry experiment."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

lean, writer, true_file, apt_file = sys.argv[1:]
ref = json.loads(Path("../observations.json").read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(*args):
    return subprocess.check_output(args, text=True).strip()


def observe(*args):
    return run(lean, "-j1", "-DwarningAsError=true", "--run", "ObservePayload.lean", *args)


def debug_section(data):
    base = struct.unpack_from("<Q", data, 40)[0]
    stride, count, n = struct.unpack_from("<HHH", data, 58)
    headers = [struct.unpack_from("<IIQQQQIIQQ", data, base + i * stride) for i in range(count)]
    string_pos, string_size = headers[n][4:6]
    names = data[string_pos:string_pos+string_size]
    for i, row in enumerate(headers):
        if names[row[0]:].split(b"\0", 1)[0] == b".gnu_debuglink":
            assert row[1] == 1 and row[2] & 2 == 0 and row[5] >= 4
            return i, row[4] + row[5] - 1
    raise ValueError("no non-allocated debug link")


assert digest(writer) == ref["writer"]
results = {}
with tempfile.TemporaryDirectory() as tmp:
    for key, src in [("true", true_file), ("apt", apt_file)]:
        case = ref["cases"][key]
        assert digest(src) == case["source"]
        out = Path(tmp) / key
        run(writer, "--set-rpath", ref["request"], "--output", out, src)
        assert digest(out) == case["emitted"]
        good = observe(src, out)
        # Preserve all loadable data. Change one final debug-link CRC byte.
        changed = bytearray(out.read_bytes())
        index, offset = debug_section(changed)
        changed[offset] ^= 1
        debug = Path(tmp) / (key + "-debug")
        debug.write_bytes(changed)
        debug.chmod(0o700)
        native = run(debug, "--version").splitlines()[0]
        path = run(writer, "--print-rpath", debug)
        finite = run(lean, "-j1", "--run", "../ObserveGeometry.lean", "--validate", debug)
        strong = subprocess.run([lean, "-j1", "--run", "ObservePayload.lean", src, debug], capture_output=True, text=True)
        assert strong.returncode != 0 and f"payload or owner name at {index}" in strong.stderr
        assert path == ref["request"] and finite == "validate=true strict=true" and digest(src) == case["source"]
        results[key] = dict(source=digest(src), output=digest(out), typed=good, altered=digest(debug), debug_section=index,
                            crc_byte=offset, changed_typed_match=False, native=native, path=path, validity=finite)
print(json.dumps(results, indent=2))
