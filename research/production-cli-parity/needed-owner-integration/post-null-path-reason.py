"""Reproduce the two PPC64 string sharing choices from repository case 61."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("fixture", "prior", "candidate", "upstream"):
    parser.add_argument("--" + key, type=Path, required=True)
args = parser.parse_args()
src = args.fixture.read_bytes()

def dynamic(data):
    header = struct.unpack_from(">16sHHIQQQIHHHHHH", data)
    sections = [struct.unpack_from(">IIQQQQIIQQ", data, header[6] + i * header[11])
                for i in range(header[12])]
    table, = [section for section in sections if section[1] == 6]
    return table, sections[table[6]]

table, pool = dynamic(src)
old = subprocess.check_output([args.prior, "--print-rpath", args.fixture]).rstrip(b"\n")
index = src.index(old + b"\0", pool[4], pool[4] + pool[5]) - pool[4]
stop = next(at for at in range(table[4], table[4] + table[5], 16)
            if src[at:at + 8] == bytes(8))
assert stop + 32 <= table[4] + table[5]
sha = lambda data: hashlib.sha256(data).hexdigest()
results = {}
with tempfile.TemporaryDirectory() as work:
    for case, reference in (("suffix", index + 1), ("empty", 0)):
        data = bytearray(src)
        struct.pack_into(">QQ", data, stop + 16, 1, reference)
        input_path = Path(work) / case
        input_path.write_bytes(data)
        for label in ("prior", "candidate", "upstream"):
            dest = Path(work) / f"{case}-{label}"
            proc = subprocess.run([getattr(args, label), "--set-rpath", "/other", "--output",
                                   dest, input_path], capture_output=True)
            row = {"status": proc.returncode, "diagnostic": proc.stderr.decode().strip(),
                   "input_unchanged": input_path.read_bytes() == data, "input_sha256": sha(data),
                   "output_sha256": sha(dest.read_bytes()) if dest.exists() else None}
            if dest.exists():
                body = dest.read_bytes()
                target, strings = dynamic(body)
                rows = list(struct.iter_unpack(">QQ", body[target[4]:target[4] + target[5]]))
                tail = rows[next(i for i,(kind,_) in enumerate(rows) if kind == 0)+1:]
                row["post_null_needed"] = [body[strings[4]+i:strings[4]+strings[5]].split(b"\0",1)[0].hex()
                                           for kind,i in tail if kind == 1]
                row["published_path"] = subprocess.check_output([args.upstream, "--print-rpath", dest]).rstrip(b"\n").hex()
            results[case + "/" + label] = row
assert args.fixture.read_bytes() == src
print(json.dumps(results, indent=2))
