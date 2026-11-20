"""Replay the corrected constructor with ELF-declared, known, and mistaken anchors."""
from pathlib import Path
import argparse
import json
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for name in ["lean", "sources", "work"]:
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
src, out = args.sources.resolve(), args.work.resolve()
out.mkdir()
def observe(file):
    return list(map(int, subprocess.check_output([src / "observer", file], text=True).split()))

def realize(source, label, anchor):
    target = out / (source.stem + "-" + label + ".so")
    if anchor is None:
        argv = [here / "Advance.lean", source, target]
    else:
        argv = [here.parent / "fixed-window-advance/External.lean", source, str(anchor), target]
    result = subprocess.run([args.lean, "--run", *argv], capture_output=True, text=True)
    if result.returncode:
        assert not target.exists()
        return dict(error=result.stderr.strip())
    return dict(observed=observe(target))

result = {}
for label in ["match", "adjacent"]:
    symbols = {}
    raw = subprocess.check_output(["readelf","-sW",src / (label + "-symbols.so")], text=True)
    for row in raw.splitlines():
        fields = row.split()
        if fields and fields[-1] in ("marker", "_GLOBAL_OFFSET_TABLE_"):
            symbols[fields[-1]] = int(fields[1], 16)
    assert len(symbols) == 2
    for origin in ["symbols", "stripped"]:
        f = src / (label + "-" + origin + ".guarded.so")
        literal, root, dynamic, paths = observe(f)
        assert root == dynamic and paths == 1
        modes = {"automatic": None} if origin == "symbols" else {"automatic": None, **symbols}
        for mode, addr in modes.items():
            actual = realize(f, mode, addr)
            if origin == "stripped" and mode == "automatic":
                assert "expected one declared GOT anchor" in actual["error"]
            elif mode == "marker":
                if literal == dynamic:
                    assert actual["observed"] == [dynamic+16, root, dynamic+16, 0]
                else:
                    assert "does not identify DYNAMIC" in actual["error"]
            else:
                assert actual["observed"] == [literal, dynamic+16, dynamic+16, 0]
            result[f.stem + "/" + mode] = actual
print(json.dumps(result, indent=2))
