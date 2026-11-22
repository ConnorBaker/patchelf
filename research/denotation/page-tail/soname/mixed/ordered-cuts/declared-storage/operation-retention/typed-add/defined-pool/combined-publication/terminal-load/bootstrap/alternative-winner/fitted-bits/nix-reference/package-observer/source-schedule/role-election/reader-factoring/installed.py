"""Compare the complete ordinary reader outputs and recompute the measured client graphs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOTS = ["Patchelf.Main", "Run", "Transaction", "Original", "AcquireWindow", "Try", "Publication"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def audit(root, alternate, records):
    repo = next(p.parent for p in HERE.parents if p.name == "research")
    pending = list(ROOTS)
    seen = set()
    lines = edges = 0
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        row = records[name]
        path = root / name.replace(".", "/")
        relative = name.replace(".", "/") + ".lean"
        candidates = [d / relative for d in (root, alternate)]
        source = next((b for f in candidates if f.exists()
                       for b in [f.read_bytes()] if sha(b) == row["source"]), None)
        if source is None:
            gitrepo, spec = repo, "15113183:lean/" + relative
            if name.startswith("Cli."):
                gitrepo = repo / "lean/.lake/packages/Cli"
                spec = "7802da01beb530bf051ab657443f9cd9bc3e1a29:" + relative
            source = subprocess.check_output(["git", "-C", gitrepo, "show", spec])
        assert sha(source) == row["source"]
        assert len(source.splitlines()) == row["physical"]
        for ext, expected in row["facets"].items():
            assert sha(Path(str(path) + ext).read_bytes()) == expected
        lines += len(source.splitlines())
        edges += len(set(row["direct"]))
        pending.extend(row["direct"])
        seen.add(name)
    return [len(seen), lines, edges]


def compare(work, sdk, old, new):
    previous = json.loads(gzip.decompress((HERE.parent / "bindings.json.gz").read_bytes()))
    current = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))
    assert sha((sdk / "lean").read_bytes()) == previous["sdk"] == current["sdk"]
    measurements = [audit(old, new, previous["modules"]), audit(new, old, current["modules"])]
    key = ",".join(ROOTS)
    assert measurements == [current["previous"][key], current["candidate"][key]]
    packages = json.loads((HERE.parents[2] / "installed-provider.json").read_text())["results"]
    reads = {}
    for name, row in packages.items():
        source = Path(row["registered"]) / "libz.so.1"
        assert sha(source.read_bytes()) == row["sha256"]
        old_out, new_out = work / "before", work / "after"
        for tier, out in [(old, old_out), (new, new_out)]:
            with out.open("wb") as output:
                subprocess.run([sdk / "lean", "-DwarningAsError=true", "--run", HERE / "Installed.lean", source],
                               env=dict(os.environ, LEAN_PATH=str(tier)), stdout=output, check=True)
        before = old_out.read_bytes()
        assert before == new_out.read_bytes() and before
        reads[name] = {"ELF": row["sha256"], "threeModeBytes": len(before), "sha256": sha(before)}
    return {"matchedBeforeAfter": measurements, "completeRoleReadings": reads}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk", type=Path)
    parser.add_argument("old", type=Path)
    parser.add_argument("new", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as w:
        result = compare(Path(w), args.sdk.resolve(), args.old.resolve(), args.new.resolve())
    print(json.dumps(result, sort_keys=True, indent=2))
