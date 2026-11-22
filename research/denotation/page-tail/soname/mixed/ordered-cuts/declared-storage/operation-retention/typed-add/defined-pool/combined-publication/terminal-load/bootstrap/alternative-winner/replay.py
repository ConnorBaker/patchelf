"""Run with LEAN_PATH bound to the 15113183 Flags VM, Lean 4.29.1 on PATH, AArch64 Linux."""
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CASES = next(p for p in HERE.parents if p.name == "declared-storage")
SENTINEL = b"retain this destination"

def generate(work):
    runpy.run_path(str(CASES / "cases.py"))["make"](work)
    data = bytearray((work / "width96").read_bytes())
    assert hashlib.sha256(data).hexdigest() == "fa316aa9c0bb2d9e1c188a10614a721ba65342e99f2a62ce99341d1ffc72ac45"
    watched = data.index(b"/original/long") + 2
    pc = 0x164
    adrp, ldrb, mov, svc = struct.unpack_from("<4I", data, pc)
    struct.pack_into("<5I", data, pc, adrp, (ldrb & ~(4095 << 10)) | (watched << 10),
                     0x53030c00, mov, svc)
    sh = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    row, = [i for i in range(count) if struct.unpack_from("<Q", data, sh + 64*i + 24)[0] == pc]
    struct.pack_into("<Q", data, sh + 64*row + 32, 20)
    file = work / "watched"
    file.write_bytes(data)
    file.chmod(0o755)
    return file

def call(script, *args):
    return subprocess.run(["lean", "--run", script, *args], capture_output=True, text=True, timeout=60)

def describe(file):
    data = file.read_bytes()
    read = call(HERE / "Counter.lean", "read", "plain", file, "x", file)
    read.check_returncode()
    value, path = read.stdout.splitlines()
    result = call(CASES.parent.parent / "Run.lean", "validate", file)
    result.check_returncode()
    return {"size": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "entry_operand": int(value), "runpath": path, "validator": result.returncode,
            "kernel_exit": subprocess.run([file], timeout=5).returncode}

def retained_exit_bits(work, images):
    # Change the same UBFX immediate on the original and each already built
    # layout. Record native behavior for the eight one-bit projections.
    exits = []
    for name, source, operand in images:
        data = source.read_bytes()
        entry, phoff = struct.unpack_from("<QQ", data, 24)
        stride, count = struct.unpack_from("<HH", data, 54)
        rows = [struct.unpack_from("<II6Q", data, phoff + stride*i) for i in range(count)]
        row, = [h for h in rows if h[0] == 1 and h[3] <= entry and entry + 20 <= h[3] + h[5]]
        ubfx = row[2] + entry - row[3] + 8
        assert struct.unpack_from("<I", data, ubfx)[0] == 0x53030c00
        observed = []
        variant = work / ("extract-bit-" + name)
        for bit in range(8):
            code = bytearray(data)
            struct.pack_into("<I", code, ubfx, 0x53000000 | (bit << 16) | (bit << 10))
            variant.write_bytes(code)
            variant.chmod(0o755)
            status = subprocess.run([variant], timeout=5).returncode
            assert status == (operand >> bit) & 1
            observed.append(status)
        exits.append(observed)
    source, first, later = exits
    return [[name for name, values in [("fitted", first), ("moved", later)]
             if values[i] == source[i]] for i in range(8)]

def replay(work):
    source = generate(work)
    original = describe(source)
    records = {}
    for mode in ["ordinary", "later"]:
        for profile in ["plain", "exit", "byte"]:
            dest = work / f"{mode}.{profile}"
            dest.write_bytes(SENTINEL)
            dest.chmod(0o755)
            result = call(HERE / "Counter.lean", mode, profile, source, "x", dest)
            record = {"rc": result.returncode, "stdout": result.stdout, "stderr": result.stderr}
            if result.returncode:
                assert dest.read_bytes() == SENTINEL
                record["sentinel_retained"] = True
            else:
                record["output"] = describe(dest)
                assert record["output"]["runpath"] == "x"
            records[dest.name] = record
    assert original["kernel_exit"] == 0 and original["entry_operand"] == 114
    assert [(records[key]["output"]["entry_operand"], records[key]["output"]["kernel_exit"])
            for key in ["ordinary.plain", "later.plain", "later.exit"]] == [(88,1), (0,0), (0,0)]
    assert all(records[key]["rc"] == 1 for key in ["ordinary.exit", "ordinary.byte", "later.byte"])
    bits = retained_exit_bits(work, [("source", source, original["entry_operand"]),
        ("fitted", work / "ordinary.plain", records["ordinary.plain"]["output"]["entry_operand"]),
        ("moved", work / "later.exit", records["later.exit"]["output"]["entry_operand"])])
    assert bits == [["fitted","moved"], [], ["fitted","moved"], ["moved"], ["fitted"], [], ["fitted"], ["fitted","moved"]]
    return {"native_single_bit_projections": bits, "product": "15113183", "request": ["--set-rpath", "x", "--output", "dest", "watched"],
            "source": original, "results": records}

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="entry-choice-") as name:
        print(json.dumps(replay(Path(name)), indent=2))
