"""Observe partial stdout, warning order, and actual file replacement for the pinned CLI."""
import argparse
import hashlib
import json
import subprocess
import struct
from pathlib import Path

parser = argparse.ArgumentParser()
for arg in ("binary", "reference", "ordinary", "late", "unnamed", "out"):
    parser.add_argument("--" + arg, required=True, type=Path)
args = parser.parse_args()
args.out.mkdir(parents=True, exist_ok=False)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

# Keep the two selected section headers and their original contents, adding one
# long NEEDED string and moving just the named pool to cover it.
seed = args.ordinary.read_bytes()
assert seed[:6] == b"\x7fELF\x02\x01"
elf = bytearray(seed)
shoff = struct.unpack_from("<Q", seed, 40)[0]
stride, count = struct.unpack_from("<HH", seed, 58)
sections = [struct.unpack_from("<IIQQQQIIQQ", seed, shoff+i*stride) for i in range(count)]
dyn, = [sec for sec in sections if sec[1] == 6]
pool_index = dyn[6]
pool = sections[pool_index]
original = seed[pool[4]:pool[4]+pool[5]]
offset = len(elf)
elf.extend(original + b"z"*65536 + b"\0")
struct.pack_into("<QQ", elf, shoff+pool_index*stride+24, offset, len(elf)-offset)
first = next(i for i in range(dyn[4], dyn[4]+dyn[5], 16)
             if struct.unpack_from("<Q", seed, i)[0] == 1)
struct.pack_into("<Q", elf, first+8, len(original))
large = args.out/"long-needed"
large.write_bytes(elf)

sentinel = b"existing destination\n"
records = {}
for impl, exe in (("lean", args.binary), ("upstream", args.reference)):
    for case in ("ordinary", "long-stdout-full", "valid-stdout-full", "late", "late-mixed", "warning", "write-failure", "stderr-full", "stdout-full"):
        src = args.unnamed if case in ("warning", "write-failure", "stderr-full") else args.late
        if case in ("ordinary", "valid-stdout-full"):
            src = args.ordinary
        if case=="long-stdout-full":
            src = large
        before = digest(src)
        dst = args.out / (impl + "-" + case)
        if case == "write-failure":
            dst.mkdir()
        else:
            dst.write_bytes(sentinel)
        if case in ("ordinary", "long-stdout-full", "valid-stdout-full", "late", "stdout-full"):
            command = [exe, "--print-needed", src]
        elif case == "late-mixed":
            command = [exe, "--print-needed", "--remove-needed", "unrelated", "--output", dst, src]
        else:
            command = [exe, "--set-rpath", "/x", "--output", dst, src]
        with open("/dev/full", "wb", buffering=0) as full:
            run = subprocess.run(command, stdout=full if case in ("long-stdout-full", "valid-stdout-full", "stdout-full") else subprocess.PIPE,
                                 stderr=full if case=="stderr-full" else subprocess.PIPE, timeout=30)
        assert digest(src) == before
        record = dict(status=run.returncode, stdout_hex=None if run.stdout is None else run.stdout.hex(),
                      stderr=None if run.stderr is None else run.stderr.decode(errors="backslashreplace"),
                      destination_sha=digest(dst) if dst.is_file() else None,
                      sentinel_preserved=dst.is_file() and dst.read_bytes()==sentinel)
        if case in ("warning", "stderr-full"):
            read = subprocess.run([exe, "--print-rpath", dst], capture_output=True)
            record["reopened_path"]=[read.returncode, read.stdout.hex()]
        if case=="ordinary":
            assert run.returncode == 0 and b"libc.so.6\n" in run.stdout
        if case=="late":
            assert run.returncode != 0 and run.stdout.endswith(b"\n") and record["sentinel_preserved"]
        if case=="late-mixed":
            assert run.returncode != 0 and record["sentinel_preserved"]
        if case=="warning":
            assert b"unnamed section" in run.stderr and record["reopened_path"]==[0,b"/x\n".hex()]
        if case=="write-failure" and impl=="lean":
            assert run.returncode != 0 and b"section reference preserved" not in run.stderr
        records[impl+"/"+case]=record

(args.out/"result.json").write_text(json.dumps(dict(binaries=[digest(args.binary),digest(args.reference)],
    inputs=[digest(args.ordinary), digest(args.late), digest(args.unnamed), digest(large)], cases=records), indent=2)+"\n")
