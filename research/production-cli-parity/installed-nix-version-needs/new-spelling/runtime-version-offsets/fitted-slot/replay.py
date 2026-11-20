"""Run 40 path commands and eight composed commands on the generated AArch64 DSOs."""
import concurrent.futures
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sources, canonical, editor, output = (Path(arg).resolve() for arg in sys.argv[1:])
output.mkdir()
for provider in ("old", "new", "providers"):
    (output / provider).symlink_to(sources / provider)
request = "$ORIGIN/providers"
cases = []
for name in json.loads((sources / "sources.json").read_bytes()):
    for mode in ("run", "force"):
        cases.append((name, sources / f"{name}.so", request, mode))
for name in ("page-00", "page-01", "page-10", "page-11"):
    for mode in ("run", "force", "abi", "print"):
        cases.append((f"canonical-{name}", canonical / f"{name}.so", request, mode))
prefix = request + ":"
boundaries = {"next": 34, "nul": 35, "last": 36, "oldnul": 41, "past": 42}
for label, length in boundaries.items():
    text = prefix + "z" * (length - len(prefix))
    cases.append((f"boundary-{label}", sources / "agreed-11.so", text, "run"))
cases.append(("boundary-equal", sources / "agreed-11.so",
              prefix + "z" * (35 - len(prefix)) + "VERS_1", "run"))


def read_path(data):
    start = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    sections = [struct.unpack_from("<II4QII2Q", data, start + 64 * i) for i in range(count)]
    dynamic = next(s for s in sections if s[1] == 6)
    string_table = sections[dynamic[6]]
    start, length = string_table[4:6]
    strings = data[start:start + length]
    for offset in range(dynamic[4], dynamic[4] + dynamic[5], 16):
        tag, index = struct.unpack_from("<QQ", data, offset)
        if tag in (15, 29):
            return {"tag": tag, "index": index,
                    "text": strings[index:strings.index(0, index)].decode(),
                    "poolOffset": start, "oldRange": strings[69:111].hex(),
                    "oldFileWindow": data[2629:2671].hex()}
    raise ValueError("output does not declare a search path")


def trial(case):
    name, source, text, mode = case
    dest = output / f"{name}-{mode}.so"
    flag_args = {"run": [], "force": ["--force-rpath"],
                 "abi": ["--force-rpath", "--set-os-abi", "Linux"],
                 "print": ["--force-rpath", "--print-needed"]}
    dest.write_bytes(b"sentinel")
    command = [editor, *flag_args[mode], "--set-rpath", text, "--output", dest, source]
    edited = subprocess.run(command, capture_output=True, text=True)
    row = {"source": hashlib.sha256(source.read_bytes()).hexdigest(),
           "request": text, "mode": mode, "rc": edited.returncode,
           "stdout": edited.stdout, "stderr": edited.stderr}
    if edited.returncode:
        row["sentinel"] = dest.read_bytes() == b"sentinel"
    else:
        data = dest.read_bytes()
        process = subprocess.run([sys.executable, "-c",
            "import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())",
            dest], capture_output=True, text=True)
        row.update(guest=[process.returncode, process.stdout.strip(), process.stderr],
                   sha=hashlib.sha256(data).hexdigest(), observation=read_path(data))
    return dest.stem, row


with concurrent.futures.ThreadPoolExecutor(max_workers=4) as threads:
    report = dict(threads.map(trial, cases))
(output / "report.json").write_text(json.dumps(report, indent=2))
