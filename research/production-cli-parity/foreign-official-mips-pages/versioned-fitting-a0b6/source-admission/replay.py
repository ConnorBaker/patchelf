"""Run with --lean SDK/bin/lean --lib 7e6a-lean-library --fit bbfc-native --growth 7e6a-native."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ("lean", "lib", "fit", "growth"):
    parser.add_argument("--" + key, required=True, type=Path)
parser.add_argument("--proof-lib", type=Path, help="additionally run original-source Fit on all controls")
args = parser.parse_args()
digest = lambda data: hashlib.sha256(data).hexdigest()
editors = {"fit": args.fit.resolve(), "growth": args.growth.resolve()}
hashes = {"fit": "f5e0443535460a18e14b90dd3a6aa75ebe3b81a5f4309922da3ccad5b5b715b5",
          "growth": "67fcf2fa414a14a1b70f55967f4feb3189a7d43806bcced6ecbbad0bd626d59f"}
for editor, path in editors.items():
    assert digest(path.read_bytes()) == hashes[editor]
original = gzip.decompress(subprocess.check_output(["git", "show",
    "471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"], cwd=here))
word = lambda pos: struct.unpack_from("<I", original, pos)[0]
sh = word(32)
count, names = struct.unpack_from("<HH", original, 48)
namebase = word(sh + 40 * names + 16)
sections = {original[namebase + word(p):].split(b"\0", 1)[0].decode(): p
            for p in range(sh, sh + 40 * count, 40)}
dyn, pool = (sections[k] for k in (".dynamic", ".dynstr"))
base, length = word(dyn + 16), word(dyn + 20)
stop = next(p for p in range(base, base + length, 8) if word(p) == 0)
assert stop + 16 <= base + length and word(stop + 8) == 0
idx = next(word(p + 4) for p in range(base, stop, 8) if word(p) == 15)
strtab = (sections[".strtab"] - sh) // 40
cases = {"source": [], "inactive": [(stop + 8, 0x34561234)],
         "need-inside": [(stop + 8, 1), (stop + 12, idx)],
         "pool-addr": [(pool + 12, word(pool + 12) + 1)],
         "sym-addr": [(sections[".dynsym"] + 12, word(sections[".dynsym"] + 12) + 1)],
         "both-link": [(sections[k] + 24, strtab) for k in (".dynamic", ".dynsym")]}
for case in ("source", "inactive", "need-inside"):
    cases[case + "-full"] = cases[case] + [(0x7d8, 1)]
with tempfile.TemporaryDirectory() as name:
    d = Path(name)
    inputs = []
    for case, changes in cases.items():
        bs = bytearray(original)
        for p, value in changes:
            struct.pack_into("<I", bs, p, value)
        (d / case).write_bytes(bs)
        inputs.append(d / case)
    source = (here.parent / "Qualification.lean").read_text().split("def main (args", 1)[0]
    (d / "Probe.lean").write_text(source + (here / "Probe.lean.in").read_text())
    pure = subprocess.check_output([args.lean.resolve(), "-DwarningAsError=true", "--run",
                                    d / "Probe.lean", *inputs], text=True,
                                   env=dict(os.environ, LEAN_PATH=str(args.lib.resolve())))
    output = {"lean": pure, "native": {}}
    for case in cases:
        entries = {}
        for label, path in editors.items():
            target = d / f"{case}-{label}-out"
            proc = subprocess.run([path, "--force-rpath", "--set-rpath", "$ORIGIN/libs",
                                   "--output", target, d / case], capture_output=True, text=True)
            entries[label] = [proc.returncode, proc.stderr.strip(),
                              digest(target.read_bytes()) if target.exists() else None]
        output["native"][case] = entries
    if args.proof_lib:
        actual = subprocess.check_output([args.lean.resolve(), "-DwarningAsError=true", "--run",
                                          here / "ActualCase.lean", *inputs], text=True,
                                         env=dict(os.environ, LEAN_PATH=str(args.proof_lib.resolve())))
        assert actual == (here / "role-cases.log").read_text()
    assert output == json.loads((here / "results.json").read_text())
    print("nine original sources, eighteen native commands and the pinned source/role results matched")
