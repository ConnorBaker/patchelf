"""Run the original-source qualifier on independently generated live-string aliases."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CONTROL = runpy.run_path(str(HERE.parent / "overlap.py"))
STRICT = "cafaa73a5d3e47bf517cd02c33cf955c2646dd782b135c8371af8b3283a4cc06"


def check(lean, source):
    original = source.read_bytes()
    assert hashlib.sha256(original).hexdigest() == STRICT
    _, rows, labels = CONTROL["PARENT"]["BASE"]["CACHE"]["sections"](original)
    pool = rows[rows[labels.index(b".dynamic")][6]]
    name = CONTROL["NAME"]
    index = 456
    start = pool[4] + index
    assert original[start:start+len(name)+1] == bytes(len(name)+1)
    cases = [("strict", None, b"", True)]
    cases += [(f"offset-{d}", index+d, b"", d >= len(name)) for d in range(len(name)+2)]
    cases += [("equal-suffix", index+len(name)-2, b":x", True),
              ("different-suffix", index+len(name)-2, b":y", False)]
    with TemporaryDirectory(prefix="patchelf-spelling-source-cases-") as tmp:
        paths = []
        for label, path, suffix, _ in cases:
            data = bytearray(original)
            if path is not None:
                struct.pack_into("<Q", data, CONTROL["RUNPATH"], path)
            if suffix:
                data[start+len(name)-len(suffix):start+len(name)] = suffix
            file = Path(tmp) / label
            file.write_bytes(data)
            paths.append(file)
        output = subprocess.check_output([lean, "-DwarningAsError=true", "--run", HERE/"Probe.lean",
                                          *paths], text=True)
        lines = output.splitlines()
        assert len(lines) == len(cases)
        for (label, _, _, accepted), file, line in zip(cases, paths, lines):
            assert line.startswith(f"(some {label}): "), line
            result = line.split("): ", 1)[1]
            assert (result == "index 456, sections 28 -> 28, validated, paired decoded, objects reopened, cache absent"
                    if accepted else result == "refused: no licensed spelling location"), (label, result)
            print(json.dumps(dict(case=label, source=hashlib.sha256(file.read_bytes()).hexdigest(),
                                  certificate=result), separators=(",", ":")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    check(args.lean, args.source)
