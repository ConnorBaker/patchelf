"""Recompile the source-bound ADD publication and run the real flag command on GNU DSOs."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
OBJECTS = next(RESEARCH.glob("**/original-dispatch/nonempty-object/ObjectAcquisition.lean")).parent
BASE = HERE.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def replay(product, public, sdk, kernel, c4_proof):
    parent = json.load(gzip.open(BASE/"bindings.json.gz"))
    record = json.loads((HERE/("c4-receipt.json" if c4_proof else "receipt.json")).read_text())
    if c4_proof:
        revised = json.load(gzip.open(BASE/"uniform-dispatch/reverse.json.gz"))
        assert parent["product"] == revised["parent"]
        parent = {"product": revised["product"], "graph": parent["graph"] | revised["reverse"]}
    assert parent["product"] == record["product"]
    assert sha(sdk/"lean") == record["compiler"]
    for mod, row in parent["graph"].items():
        tiers = [product] if mod.startswith(("Patchelf.", "Cli.")) else ([c4_proof, public] if c4_proof else [public])
        path = next(t.joinpath(*mod.split(".")) for t in tiers if t.joinpath(*mod.split(".")).with_suffix(".lean").is_file())
        for suffix, digest in {".lean": row["source"], **row["facets"]}.items():
            assert sha(path.with_suffix(suffix)) == digest, (mod, suffix)
    with tempfile.TemporaryDirectory(prefix="patchelf-watch-publication-") as tmp:
        w = Path(tmp)
        env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"],
                            "LEAN_PATH": os.pathsep.join(map(str, [w, *([c4_proof] if c4_proof else []), public, product]))}
        def run(*args):
            return subprocess.run(args, cwd=w, env=env, text=True, check=True, stdout=subprocess.PIPE).stdout
        for key, row in record["upper"].items():
            src = {"public": public, "objects": OBJECTS, "lower": BASE, "here": HERE,
                   "refusal": BASE/record["refusal"]}[row["from"]]
            shutil.copyfile(src/(key+".lean"), w/(key+".lean"))
        for patch in [BASE/"nonempty-object/objects.patch", BASE/"nonempty-object/accepted.patch", HERE/"publication.patch", *([HERE/"c4.patch"] if c4_proof else [])]:
            run("patch", "-s", "-p1", "-i", patch)
        def build(key):
            row = record["upper"][key]
            assert sha(w/(key+".lean")) == row["source"], key
            run(sdk/"lean", "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-o", key+".olean", key+".lean")
            assert sha(w/(key+".olean")) == row["olean"], key
        pending = set(record["upper"])
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            while pending:
                ready = [key for key in sorted(pending) if not pending.intersection(record["upper"][key]["imports"])]
                assert ready, pending
                list(pool.map(build, ready))
                pending.difference_update(ready)
        audit = run(sdk/"lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", HERE/"Audit.lean")
        assert audit.strip() == json.loads((HERE/"checks.json").read_text())["c4" if c4_proof else "6031"], audit
        if kernel:
            run(sdk/"leanchecker", "--fresh", "FileResult")
        fixture = runpy.run_path(str(BASE/"replay.py"))
        sources = {f"{kind}-{bool(entry)}-{hide}": src for kind,entry,hide,src in fixture["PARENT"]["sources"](w)}
        fixture["extra"](w, sources)
        inputs = w/"inputs"
        inputs.mkdir()
        for key, digest in record["inputs"].items():
            assert sha(sources[key]) == digest,key
            os.link(sources[key], inputs/key)
        result = run(sdk/"lean", "-DwarningAsError=true", "--run", HERE/"Package.lean", w/"result.so",
                     *[inputs/k for k in record["cases"]])
        assert result == (HERE/"commands.txt").read_text(),result
        print(result,end="")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ["product", "public", "sdk"]:
        parser.add_argument(key, type=lambda s: Path(s).resolve())
    parser.add_argument("--c4-proof", type=lambda s: Path(s).resolve())
    parser.add_argument("--skip-kernel", action="store_true")
    args = parser.parse_args()
    replay(args.product,args.public,args.sdk,not args.skip_kernel,args.c4_proof)
