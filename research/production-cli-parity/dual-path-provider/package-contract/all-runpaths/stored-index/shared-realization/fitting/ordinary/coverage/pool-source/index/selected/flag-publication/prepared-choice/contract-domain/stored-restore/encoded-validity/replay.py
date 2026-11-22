"""Replay the growing FORCE validity bridge using the 3785 Flags and encoded-os research prefixes."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
OS = runpy.run_path(str(HERE.parent / "encoded-os/replay.py"))
SELECTED = next(d for d in HERE.parents if d.name == "selected")
MEASURE = runpy.run_path(str(SELECTED / "segment-source/measure.py"))["measure"]
PRODUCT = "3785b44c44e0c120ba7bfdfa451eff0ca2d25cad"
BASE = "561633de4fa15fcea673f81e3dfb5a87583b5fdc"
PROOFS = ["Patchelf.Elf.Tactic.SpliceSimprocAttr", "Patchelf.Elf.Tactic.SpliceSimproc",
          "Patchelf.Elf.ByteRoundtrip"]
ROOTS = ["LayoutCommit", "EncodedValidity", "ValidatedFirst", "ValidityCases", "ProfileCases"]
FACETS = [".olean", ".olean.private", ".olean.server", ".ir"]

def sha(b):
    return hashlib.sha256(b).hexdigest()

def cases(src43, src40):
    # ELF64, little endian. Fixture provenance is verified via the unchanged OS replay.
    s = src43
    shoff = struct.unpack_from("<Q", s, 40)[0]
    shent = struct.unpack_from("<H", s, 58)[0]
    comment = shoff + shent * 23
    old, size = struct.unpack_from("<QQ", s, comment + 24)
    head = bytearray(s)
    head[old:old + size] = bytes(size)
    struct.pack_into("<QQ", head, comment + 24, 32, 0)
    equal = bytearray(s)
    equal.extend(bytes(1130984 - len(s)))
    phoff = struct.unpack_from("<Q", s, 32)[0]
    phent, n = struct.unpack_from("<HH", s, 54)
    row, = [phoff + phent*i for i in range(n)
            if struct.unpack_from("<I", s, phoff + phent*i)[0] == 0x60000001]
    struct.pack_into("<Q", equal, row + 8, len(equal)-1)
    marked = bytearray(s)
    assert marked[1048719] == 0
    marked[1048719] = 165
    return {"43": s, "40": src40, "head32": head, "equal": equal, "marked": marked}

def verify(sdk, lower, parent, work, src43, src40, record):
    def git(*args):
        return sp.check_output(["git", "-C", OS["REPO"], *args])
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [work, parent, lower])),
                        "PATH": str(sdk) + os.pathsep + os.environ["PATH"]}
    def run(*args):
        p = sp.run(args, cwd=work, env=env, capture_output=True, text=True)
        if p.returncode: raise RuntimeError(f"{args}: {p.stderr}{p.stdout}")
        return p.stdout.strip()
    assert "version 4.29.1" in run(sdk / "lean", "--version")
    def build(f):
        run(sdk / "lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
            "-o", f.with_suffix(".olean"), f)
    receipt_rel = (HERE.parent / "encoded-os/results.json").relative_to(OS["REPO"])
    receipt = json.loads(git("show", f"{BASE}:{receipt_rel}"))
    assert sha(OS["NORMAL"].read_bytes()) == receipt["nativeLedger"]
    assert sha(OS["HISTORY"].read_bytes()) == receipt["prior"]
    native = json.loads(gzip.decompress(OS["NORMAL"].read_bytes()))
    assert native["source"] == PRODUCT
    # Lean selects package roots as directories. Give the proof-only Patchelf modules
    # the same complete native namespace without copying or recompiling the native product.
    for n, rec in native["modules"].items():
        f = Path(*n.split(".")).with_suffix(".lean")
        if not (lower / f).is_file(): continue
        (work / f).parent.mkdir(parents=True, exist_ok=True)
        for ext in [".lean", *rec["facets"]]:
            dest = work / f.with_suffix(ext)
            dest.symlink_to(lower / f.with_suffix(ext))
    for n in PROOFS:
        f = Path(*n.split(".")).with_suffix(".lean")
        source = git("show", f"{PRODUCT}:lean/{f}")
        (work / f).parent.mkdir(parents=True, exist_ok=True)
        (work / f).write_bytes(source)
        build(f)
        if (lower / f.with_suffix(".olean")).is_file():
            assert (lower / f).read_bytes() == source
            for ext in FACETS:
                assert (work / f.with_suffix(ext)).read_bytes() == (lower / f.with_suffix(ext)).read_bytes(), (n, ext)
    # The older parent manifest records public objects for these module-mode research files.
    # Re-elaborate both and compare every private/server/IR facet to the actual selected copy.
    sidecars = ["PublicationProjection", "SharedCheck"]
    for n in sidecars:
        f = Path(n + ".lean")
        shutil.copyfile(parent / f, work / f)
        build(f)
        for ext in FACETS:
            assert (work / f.with_suffix(ext)).read_bytes() == (parent / f.with_suffix(ext)).read_bytes(), (n, ext)
    old = json.loads(gzip.decompress(OS["HISTORY"].read_bytes()))["MovedParse"]
    (work / "MovedParse.lean").write_bytes(git("cat-file", "blob", old["blob"]))
    for n in ["MovedParse", *ROOTS[1:]]:
        f = Path(n + ".lean")
        if n != "MovedParse": shutil.copyfile(HERE / f, work / f)
        build(f)
        assert run(sdk / "leanchecker", n) == ""
    audit = run(sdk / "lean", "-DwarningAsError=true", HERE / "Audit.lean")
    profile_audit = OS["audit_driver"]("ProfileCases", work, run, sdk)
    graph, _ = MEASURE(sdk, work, lower, native["modules"], ROOTS, middle=parent)
    parent_rel = (HERE.parent / "encoded-os/bindings.json.gz").relative_to(OS["REPO"])
    previous = json.loads(gzip.decompress(git("show", f"{BASE}:{parent_rel}")))
    def closure(n):
        seen = set()
        def visit(k):
            if k in seen: return
            seen.add(k)
            for d in graph[k]["direct"]: visit(d)
        visit(n)
        return seen
    for n in closure("LayoutCommit"):
        x, y = graph[n], previous[n]
        assert (x["sourceSHA"], {k:x["facets"][k] for k in y["facets"]}, sorted(set(x["direct"]))) == (y["source"], y["facets"], y["direct"]), n
    def cost(n):
        ns = closure(n)
        return dict(modules=len(ns), lines=sum(graph[k]["physical"] for k in ns),
                    edges=sum(len(set(graph[k]["direct"])) for k in ns))
    result = {"product": PRODUCT, "parent": BASE, "movedParseBlob": old["blob"],
              "cost": {n: cost(n) for n in ROOTS}, "audit": audit, "profileAudit": profile_audit,
              "rebuiltParent": {n: graph[n] for n in sidecars},
              "newBindings": {n: graph[n] for n in sorted(set(graph) - closure("LayoutCommit"))},
              "cases": {}}
    original_rows = json.loads((HERE.parent / "encoded-os/results.json").read_text())["cases"]
    controls = {"43": ("ok","ok"), "40": ("ok","OS program payload changed"),
                "head32": ("planned write separation","ok")}
    for key, data in cases(src43, src40).items():
        (work / "input").write_bytes(data)
        row = {"original": sha(data)}
        if key in controls:
            row["ordinary"] = run(sdk / "lean", "--run", "ValidityCases.lean", "input", "out", *controls[key])
            row["output"] = sha((work / "out").read_bytes())
            if key in original_rows:
                assert (row["original"], row["output"]) == (original_rows[key]["input"], original_rows[key]["layoutBytes"])
        else:
            row["profile"] = run(sdk / "lean", "--run", "ProfileCases.lean", "input")
        if key in ("equal", "head32"):
            driver = HERE.parent / "StoredCase.lean"
            assert driver.read_bytes() == git("show", f"{BASE}:{driver.relative_to(OS['REPO'])}")
            row["file"] = run(sdk / "lean", "-DwarningAsError=true", "--run", driver,
                              "input", "published", "$ORIGIN/../lib")
            row["published"] = sha((work / "published.normal").read_bytes())
        result["cases"][key] = row
    output = HERE / "results.json"
    if record:
        with output.open("x") as f: f.write(json.dumps(result, indent=2) + "\n")
    else:
        assert result == json.loads(output.read_text())
    print(json.dumps(result["cost"]), audit, profile_audit, sep="\n")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for flag in ["sdk", "product", "research"]:
        p.add_argument("--" + flag, required=True, type=Path)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--installed", type=Path)
    g.add_argument("--originals", type=Path, help="directory with byte-identical src43 and src40")
    p.add_argument("--record", action="store_true", help=argparse.SUPPRESS)
    a = p.parse_args()
    if a.originals:
        s43, s40 = [(a.originals / ("src"+k)).read_bytes() for k in ["43", "40"]]
    else:
        originals = OS["fixture_gen"](a.installed)
        s43, s40 = (originals[k] for k in ["43", "40"])
    with tempfile.TemporaryDirectory(prefix="typed-growing-validity-") as t:
        verify(a.sdk.resolve(), a.product.resolve(), a.research.resolve(), Path(t).resolve(), s43, s40, a.record)
