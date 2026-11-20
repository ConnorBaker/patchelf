"""Compile a self-reading PIE, add a key inside an unowned interval, and compare file edits."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--editor", type=Path, required=True)
parser.add_argument("--upstream", type=Path, required=True)
parser.add_argument("--cc", default="cc")
parser.add_argument("--placement", choices=["middle", "start"], default="middle")
parser.add_argument("--work", type=Path, required=True)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
editor, upstream = args.editor.resolve(), args.upstream.resolve()
source = work / "original"
subprocess.run([args.cc, Path(__file__).with_name("application.c"), "-Wl,-rpath,/old",
                "-o", source], check=True)

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def observe(path):
    guest = subprocess.run([path, str(offset), marker.decode()], capture_output=True)
    return {"guest": guest.returncode, "countAndPosition": guest.stdout.decode().strip(),
            "sha256": digest(path), "size": path.stat().st_size}

data = bytearray(source.read_bytes())
if data[:6] != b'\x7fELF\x02\x01':
    raise ValueError("This control uses little-endian ELF64")
ph, sh = struct.unpack_from("<QQ", data, 32)
ehsize, pent, pn, sent, sn = struct.unpack_from("<5H", data, 52)
ranges = [(0, ehsize), (ph, ph + pent * pn), (sh, sh + sent * sn)]
for i in range(pn):
    p = ph + i * pent
    kind = struct.unpack_from("<I", data, p)[0]
    start, _, _, size = struct.unpack_from("<4Q", data, p + 8)
    if kind and size:
        ranges.append((start, start + size))
for i in range(sn):
    p = sh + i * sent
    kind = struct.unpack_from("<I", data, p + 4)[0]
    start, size = struct.unpack_from("<QQ", data, p + 24)
    if kind not in (0, 8) and size:
        ranges.append((start, start + size))
last = 0
marker = b"application-owned-bytes-read-by-the-running-ELF"
for start, stop in sorted(ranges):
    if start - last >= 2 * len(marker):
        offset = last if args.placement == "start" else (last + start - len(marker)) // 2
        break
    last = max(last, stop)
else:
    raise ValueError("The compiler produced no suitable interior gap")
assert max(r[1] for r in ranges) == len(data)
assert marker not in data and not any(data[offset:offset+len(marker)])
data[offset:offset+len(marker)] = marker
source.write_bytes(data)
result = {"editor": digest(editor), "upstream": digest(upstream), "gap": [last, start],
          "offset": offset, "marker": marker.decode(), "source": observe(source), "cases": []}
assert result["source"]["guest"] == 0
for label, tool in [("candidate", editor), ("upstream", upstream)]:
    for mode, flags in [("ordinary", []), ("printAndSet", ["--print-rpath"])]:
        for req in ["/n", "/lib/" + 200 * "z"]:
            target = work / f"{label}-{mode}-{len(req)}"
            subprocess.run([tool, *flags, "--set-rpath", req, "--output", target, source],
                           check=True, capture_output=True)
            observed = observe(target)
            observed.update(editor=label, mode=mode, request=req,
                            pathMatches=subprocess.check_output([upstream, "--print-rpath", target])
                            == req.encode() + b"\n")
            result["cases"].append(observed)
original_output = work / "candidate-ordinary-205"
patch = bytearray(original_output.read_bytes())
original_slot = bytes(patch[offset:offset+len(marker)])
patch[offset:offset+len(marker)] = marker
restored = work / "counterfactual"
restored.write_bytes(patch)
restored.chmod(0o755)
probe = subprocess.run([restored, str(offset), marker.decode()], capture_output=True)
printed = subprocess.run([upstream, "--print-rpath", restored], capture_output=True)
result["counterfactual"] = {"previousBytesHex": original_slot.hex(),
    "guest": probe.returncode, "stdout": probe.stdout.decode(errors="replace").strip(),
    "stderr": probe.stderr.decode(errors="replace").replace(str(restored), "OUTPUT").strip(),
    "pathMatches": printed.stdout == ("/lib/" + 200 * "z" + "\n").encode()}
(work / "observations.json").write_text(json.dumps(result, indent=2) + "\n")
