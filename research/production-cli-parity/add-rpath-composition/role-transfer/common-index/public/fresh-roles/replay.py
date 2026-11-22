"""Rebind the one ADD fresh-election proof over an authenticated b606 or 8d616 product."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parent
ORIGIN = PUBLIC / "original-roles"
RESEARCH = next(p for p in HERE.parents if p.name == "research")
ELECTION = next((RESEARCH / "denotation/page-tail").rglob("source-schedule/role-election/Elected.lean")).parent
ELECTORS = """ActualMapped CountPair CountSupports CountsForRows Dispatch Elected Elections FixedFile GroupPair
HashFrame HashReplay HashSource IndexByte MappedBody MappedGroups MappedNameCells MappedPair NameCore
NameFootprint NoteMemoryView Paired Preparation Read Requested RoleFootprint RolePlan RolesLight RowPair
ScalarRole SectionPair SectionRun StoredSections StringReads WorldPairs""".split()
sys.dont_write_bytecode = True


def sha(b):
    return hashlib.sha256(b).hexdigest()


def historical(work):
    package = runpy.run_path(str(ELECTION / "replay.py"))
    records = package["gz"](ELECTION / "bindings.json.gz")["modules"]
    for name in ELECTORS:
        file = name + ".lean"
        if name in ("Read", "Preparation"):
            b = (HERE / file).read_bytes()
        else:
            if name in package["OURS"]:
                b = (ELECTION / file).read_bytes()
            elif name in ("SectionRun", "SectionPair", "StoredSections", "RowPair"):
                b = (package["SECTIONS"] / file).read_bytes()
            elif name in package["PREFLIGHT"]["ORDER"]:
                b = package["PREFLIGHT"]["source"](name).encode()
            else:
                b = package["MAPPED"]["source"](name)
            assert sha(b) == records[name]["source"], name
        (work / file).write_bytes(b)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "port.patch"], cwd=work, check=True)


def fixtures(b):
    runpy.run_path(str(PUBLIC.parent / "replay.py"))["generate"](b)
    original = (b / "aligned").read_bytes()
    alias = runpy.run_path(str(ORIGIN / "alias.py"))["build"]
    for off in (0, 1):
        (b / f"alias{off}").write_bytes(alias(original, off))
    with tarfile.open(PUBLIC / "named-site/normal-native-8d616f014/three-fixtures.tar.gz") as archive:
        for member, name in [("source", "common"), ("third", "separate"), ("out54", "out54")]:
            (b / name).write_bytes(archive.extractfile(member).read())
    shadow = runpy.run_path(str(PUBLIC / "named-site/cases.py"))["shadowed"]
    for name, partial in [("partial", True), ("full", False)]:
        (b / name).write_bytes(shadow((b / "common").read_bytes(), partial))
    old = bytearray(original)
    table = struct.unpack_from("<Q", old, 40)[0]
    n = struct.unpack_from("<H", old, 60)[0]
    [area] = [struct.unpack_from("<QQ", old, table+64*i+24) for i in range(n)
              if struct.unpack_from("<I", old, table+64*i+4)[0] == 6]
    [row] = [p for p in range(area[0], sum(area), 16) if struct.unpack_from("<Q", old, p)[0] == 29]
    struct.pack_into("<Q", old, row, 15)
    (b / "rpath").write_bytes(old)


def verify(sdk, product, work, named):
    old = runpy.run_path(str(ORIGIN / "replay.py"))
    baseline = PUBLIC / ("named-site/bindings.json.gz" if named else "bindings.json.gz")
    parent = json.load(gzip.open(baseline))
    g = parent["roster"]
    nodes = old["closure"](g, ["Patchelf.Main"])
    assert len(nodes) == 146
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [work, product])),
                        "PATH": str(sdk) + os.pathsep + os.environ["PATH"]}
    for k in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "PATCHELF_DEBUG"):
        env.pop(k, None)
    def run(*args, check=True):
        return subprocess.run(args, cwd=work, env=env, text=True, capture_output=True, check=check)
    def deps(file):
        paths = run(sdk/"lean", "--deps", file).stdout.splitlines()
        return sorted({".".join(Path(p).relative_to(root).with_suffix("").parts)
                       for p in paths for root in (work, product) if Path(p).is_relative_to(root)})
    def authenticate(m):
        file = product / (m.replace(".", "/") + ".lean")
        row = g[m]
        assert sha(file.read_bytes()) == row["source"] and deps(file) == sorted(row["direct"]), m
        for ext, h in row["facets"].items():
            assert sha(file.with_suffix(ext).read_bytes()) == h, (m, ext)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(authenticate, sorted(nodes)))

    historical(work)
    supplied = runpy.run_path(str(old["SHARED"] / "replay.py"))["lower"]()
    for m in old["BASE"]:
        f = work / (m + ".lean")
        if f.exists():
            assert f.read_bytes() == supplied[m], m
        f.write_bytes(supplied[m])
    for m in ["IndexWindows", "Original", "Source", "StoredSource"]:
        shutil.copyfile(ORIGIN / (m+".lean"), work / (m+".lean"))
    if named:
        run("git", "apply", "--no-index", "--unsafe-paths", ORIGIN / "named/changes.patch")
    for m in ["FreshAdd", "CheckFresh"]:
        shutil.copyfile(HERE / (m+".lean"), work / (m+".lean"))
    files = {f.stem: f for f in work.glob("*.lean")}
    graph = {m: set(re.findall(r"^(?:public |meta )*import (?:all )?([\w.]+)", f.read_text(), re.M))
             for m, f in files.items()}
    records = {}
    def build(m):
        f = files[m]
        direct = deps(f)
        out = run(sdk/"lean", *old["FLAGS"], "-o", m+".olean", f.name)
        return m, {"source":sha(f.read_bytes()), "physical":len(f.read_bytes().splitlines()), "direct":direct,
                   "facets":{".olean":sha(f.with_suffix(".olean").read_bytes())}}
    todo = set(files)
    while todo:
        layer = sorted(m for m in todo if not graph[m] & todo)
        assert layer
        with ThreadPoolExecutor(4) as pool:
            records.update(pool.map(build, layer))
        todo.difference_update(layer)
    all_rows = g | records
    def cost(roots):
        cone = old["closure"](all_rows, roots)
        return [len(cone), sum(all_rows[m]["physical"] for m in cone), sum(len(all_rows[m]["direct"]) for m in cone)]
    run(sdk/"leanchecker", "--fresh", "FreshAdd")
    b = work / "inputs"
    fixtures(b)
    cases = {}
    for n in ("aligned", "alias0", "alias1", "missing", "common", "separate", "partial", "full", "rpath"):
        src = b / n
        orig = sha(src.read_bytes())
        proof = b / (n+".derived")
        dest = b / (n+".public")
        dest.write_bytes(b"sentinel")
        q = run(sdk/"lean", "--run", "CheckFresh.lean", src, proof, check=False)
        cli = run(sdk/"lean", "--run", ORIGIN/"Run.lean", "--add-rpath", "x", "--output", dest, src, check=False)
        assert orig == sha(src.read_bytes())
        assert (cli.returncode == 0) != (dest.read_bytes() == b"sentinel")
        cases[n] = {"source":orig, "qualification":[q.returncode, q.stdout.strip(), q.stderr.strip()],
                    "certified":sha(proof.read_bytes()) if proof.exists() else None,
                    "cli":[cli.returncode, cli.stdout.strip(), cli.stderr.strip()], "destination":sha(dest.read_bytes())}
    if named:
        assert (b/"common.derived").read_bytes() == (b/"out54").read_bytes()
    assert all((b/(n+".derived")).read_bytes() == (b/(n+".public")).read_bytes() for n in ("aligned","alias1"))
    return {"product":parent["product"], "parent":sha(baseline.read_bytes()), "sdk":sha((sdk/"lean").read_bytes()),
            "modules":records, "cases":cases, "cost":{n:cost([n]) for n in ("Patchelf.Main","StoredSource","FreshAdd","CheckFresh")}
                    | {"Main and fresh proof":cost(["Patchelf.Main","FreshAdd"])}}


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("sdk", type=Path)
    a.add_argument("product", type=Path)
    a.add_argument("--named", action="store_true")
    args = a.parse_args()
    with tempfile.TemporaryDirectory(prefix="add-fresh-") as root:
        result = verify(args.sdk.resolve(), args.product.resolve(), Path(root), args.named)
        receipt = HERE / ("named.json.gz" if args.named else "baseline.json.gz")
        assert result == json.load(gzip.open(receipt))
        print(json.dumps(result["cost"], indent=2))
