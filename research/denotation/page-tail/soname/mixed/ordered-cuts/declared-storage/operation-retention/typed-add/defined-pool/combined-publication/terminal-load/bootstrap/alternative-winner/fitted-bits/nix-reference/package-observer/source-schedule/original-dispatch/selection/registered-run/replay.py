"""Migrate the original Run client on the two sealed product/proof tiers."""
import argparse
import gzip
import hashlib
import json
import os
import re
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
SELECTION = HERE.parent
DISPATCH = SELECTION.parent
SCHEDULE = DISPATCH.parent
ELECTION = SCHEDULE / "role-election"
READER = ELECTION / "reader-factoring"
REPO = next(p.parent for p in HERE.parents if p.name == "research")
ROOTS = ["Patchelf.Main", "Run", "Transaction", "Original", "AcquireWindow", "Try", "Publication"]
KEY = "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3"
WANTED = "$ORIGIN/new"
SENTINEL = b"sentinel"
PREFIX = "A" * 96


def sha(b):
    return hashlib.sha256(b).hexdigest()


def manifest(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def invoke(sdk, tier, *args, cwd=None, check=True):
    env = dict(os.environ, LEAN_PATH=str(tier), PATH=str(sdk) + ":" + os.environ["PATH"])
    return subprocess.run(args, cwd=cwd or tier, env=env, check=check, capture_output=True, text=True)


def clone(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        os.link(source.resolve(), target)
    except OSError:
        shutil.copyfile(source, target)


def cone(nodes, roots):
    pending = list(roots)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(nodes[name]["direct"])
    return [len(seen), sum(nodes[n]["physical"] for n in seen),
            sum(len(nodes[n]["direct"]) for n in seen)]


def compile_clients(sdk, old, selected, upper):
    previous = manifest(READER / "bindings.json.gz")
    bindings = manifest(SELECTION / "bindings.json.gz")
    assert sha((sdk / "lean").read_bytes()) == previous["sdk"]
    records = dict(bindings["modules"])
    upper.mkdir()
    for n, row in records.items():
        rel = n.replace(".", "/")
        for ext, digest in row["facets"].items():
            src = selected / (rel + ext)
            assert sha(src.read_bytes()) == digest
            clone(src, upper / (rel + ext))
        source = selected / (rel + ".lean")
        if source.exists():
            assert sha(source.read_bytes()) == row["source"]
            clone(source, upper / (rel + ".lean"))
    for n, path in [("WindowPolicy", DISPATCH / "WindowPolicy.lean"), ("Run", DISPATCH / "EnrolledRun.lean"),
                    ("Transaction", SCHEDULE / "Transaction.lean"), ("Try", SCHEDULE / "returned-file/Try.lean")]:
        source = upper / (n + ".lean")
        shutil.copyfile(path, source)
        deps = invoke(sdk, upper, sdk / "lean", "--deps", source).stdout.splitlines()
        local = sorted({".".join(Path(p).relative_to(upper).with_suffix("").parts)
                        for p in deps if Path(p).is_relative_to(upper)})
        invoke(sdk, upper, sdk / "lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
               "-o", n + ".olean", n + ".lean")
        records[n] = {"physical": len(source.read_bytes().splitlines()), "source": sha(source.read_bytes()),
                      "direct": local, "facets": {".olean": sha((upper / (n + ".olean")).read_bytes())}}
    audit = runpy.run_path(str(READER / "installed.py"))["audit"]
    old_seven = audit(old, selected, previous["modules"])
    new_seven = audit(upper, old, records)
    ref = records["WindowPolicy"]
    assert ref["direct"] == ["Apply"]
    assert records["Run"]["direct"] == ["WindowPolicy"]
    assert [old_seven, new_seven] == [[212, 38556, 453], [213, 38663, 454]]
    roots = {n: [cone(previous["modules"], [n]), cone(records, [n])] for n in ROOTS}
    return {"addedLeaves": {n: records[n] for n in ["WindowPolicy", "Run", "Transaction", "Try"]},
            "roots": roots, "seven": [old_seven, new_seven],
            "sevenAndSelectionAuditRoots": cone(records, ROOTS + ["SelectedPackage", "Secondary", "Canonical"]),
            "selectedInventoryParent": sha((SELECTION / "bindings.json.gz").read_bytes()),
            "oldInventoryParent": sha((READER / "bindings.json.gz").read_bytes())}


def fixtures(work):
    work.mkdir()
    runpy.run_path(str(SCHEDULE / "returned-file/replay.py"))["cases"](work)
    subprocess.run([sys.executable, SCHEDULE.parents[1] / "make.py", work], cwd=REPO, check=True)
    group = runpy.run_path(str(DISPATCH / "package.py"))["make"](DISPATCH.parents[3], work / "pkg")
    assert sha(group.read_bytes()) == "59970b29a50c9ec71263f52982192389855b3e58edaf4c67ed98873d584f19ea"
    both = bytearray(group.read_bytes())
    struct.pack_into("<Q", both, 448, 8)
    (work / "pkg/both.so").write_bytes(both)
    asm = runpy.run_path(str(SCHEDULE.parent / "overlap.py"))["ASSEMBLY"]
    (work / "prefix.s").write_text(asm.read_text().replace("EXPORT_NAME", "stub"))
    subprocess.run(["as", "prefix.s", "-o", "prefix.o"], check=True, cwd=work)
    subprocess.run(["ld", "-s", "-shared", "--hash-style=gnu", "-soname", PREFIX,
                    "-rpath", PREFIX + "/old", "prefix.o", "-o", "prefix.so"], check=True, cwd=work)
    assert (work / "prefix.so").read_bytes().index((PREFIX + "/old").encode()) + 45 == 580
    return group


def matrix(sdk, old, new, work):
    files = work / "files"
    two = fixtures(files)
    provider = json.loads((SCHEDULE.parent / "installed-provider.json").read_text())["results"]
    library = Path(provider["original"]["registered"]) / "libz.so.1"
    assert sha(library.read_bytes()) == provider["original"]["sha256"]
    load = runpy.run_path(str(SCHEDULE.parent / "installed-provider.py"))["load"]
    ordinary = runpy.run_path(str(ELECTION / "ordinary.py"))["ordinary"]
    result = {}
    for name, tier in [("old", old), ("typed", new)]:
        dest = work / name
        dest.mkdir()
        nine = ordinary(tier, sdk, files, dest)
        result[name] = {"originalNine": nine, "extra": {}}
    assert result["old"]["originalNine"] == json.loads((ELECTION / "normal.json").read_text())
    delta = [(k, f) for k, row in result["old"]["originalNine"].items()
             for f in row if row[f] != result["typed"]["originalNine"][k][f]]
    assert delta == [("all32-0-fallback", "stderr")]

    def extra(record):
        family, src, text, va, mask, mode, name, tier = record
        label = family + "-" + mode
        tree = work / name / label
        tree.mkdir()
        if family == "installed":
            for directory in ["old", "new"]:
                shutil.copytree(library.parent / directory, tree / directory)
        out = tree / "libz.so.1" if family == "installed" else tree / "lib.so"
        out.write_bytes(SENTINEL)
        out.chmod(0o755)
        before = src.read_bytes()
        p = invoke(sdk, tier, sdk / "lean", "--run", tier / "Run.lean", mode, src, out, text, KEY, str(va), str(mask),
                   check=False)
        assert before == src.read_bytes() and p.returncode in (0, 1)
        b = out.read_bytes()
        row = {"source": sha(before), "output": sha(b), "bytes": len(b), "status": p.returncode,
               "stderr": p.stderr.replace(str(out), "DEST").replace(str(src), "SOURCE"), "stdout": p.stdout}
        if p.returncode:
            assert b == SENTINEL
        else:
            dynamic = subprocess.check_output(["readelf", "-dW", out], text=True)
            runpaths = re.findall(r"\(RUNPATH\).*?\[(.*?)\]", dynamic)
            assert runpaths == [text], (family, mode, runpaths)
            if family == "prefix":
                sonames = re.findall(r"\(SONAME\).*?\[(.*?)\]", dynamic)
                assert sonames == [text], sonames
            if family == "installed":
                r = load(out, va)
                r.check_returncode()
                row["native"] = json.loads(r.stdout)
                assert row["native"] == provider[mode]["native"]
                assert b == (Path(provider[mode]["registered"]) / "libz.so.1").read_bytes()
            if family in ("two", "satisfied"):
                r = subprocess.run([sys.executable, DISPATCH / "package.py", out], cwd=src.parent, check=True,
                                   capture_output=True, text=True)
                row["native"] = json.loads(r.stdout)
                assert row["native"]["provider"] == 99 and row["native"]["linux"] == 0
            if family == "prefix":
                r = subprocess.check_output([sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).stub())", out], text=True)
                assert r.strip() == "42"
                row["stub"] = 42
                row["differences"] = [(i, x, y) for i, (x, y) in enumerate(zip(before, b)) if x != y]
                assert len(before) == len(b) and len(row["differences"]) <= 4
            row["admission"] = invoke(sdk, new, sdk / "lean", "-DwarningAsError=true", "--run", HERE / "Admission.lean",
                                      src, out, text, KEY, str(va), str(mask)).stdout.strip()
        return name, label, row

    inputs = [("prefix", files / "prefix.so", PREFIX, 580, 255),
              ("two", two, "sampled", 4194624, 255),
              ("satisfied", files / "pkg/both.so", "sampled", 4194624, 255),
              ("installed", library, WANTED, 330925, 191),
              ("separated", files / "separated.so", WANTED, 482, 191)]
    cases = [(*item, mode, n, t) for item in inputs for mode in ["default", "fallback", "veto", "unused"]
             for n, t in [("old", old), ("typed", new)]]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for n, label, data in pool.map(extra, cases):
            result[n]["extra"][label] = data
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for a in ["sdk", "old", "selected"]:
        parser.add_argument(a, type=Path)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    sdk, old, selected = (p.resolve() for p in (args.sdk, args.old, args.selected))
    with tempfile.TemporaryDirectory(prefix="registered-run-") as tmp:
        work = Path(tmp)
        new = work / "rebound"
        bindings = compile_clients(sdk, old, selected, new)
        for n in ["Run", "Try", "Transaction"]:
            invoke(sdk, new, sdk / "leanchecker", "--fresh", n)
        actual = {"bindings": bindings, "outcomes": matrix(sdk, old, new, work)}
    if args.record:
        args.record.write_text(json.dumps(actual, sort_keys=True, indent=2) + "\n")
    else:
        assert json.loads((HERE / "verified.json").read_text()) == json.loads(json.dumps(actual))
        print("Verified both seven-root inventories, the three rebound kernels and all 58 actual command executions.")


if __name__ == "__main__":
    main()
