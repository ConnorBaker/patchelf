"""Rebuild the joined registered file theorem and the separate acquisition implication."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import runpy
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
base = runpy.run_path(str(PARENT / "source-proof/replay.py"))
G = base["G"]
GRAPH = base["GRAPH"] | json.loads((HERE / "joined-bindings.json").read_text())
LAWS = ("OriginalReader", "Select", "Acquisition")


def run(sdk, product, public, inputs, work):
    lo, up = work / "lib", work / "upper"
    up.mkdir()
    for n, row in base["PRODUCT"].items():
        f = G["path"](n)
        (lo / f).parent.mkdir(parents=True, exist_ok=True)
        for ext, sha in {".lean": row["source"], **row["facets"]}.items():
            old = (product / f).with_suffix(ext)
            assert G["digest"](old) == sha, n
            shutil.copyfile(old, (lo / f).with_suffix(ext))
    (work / "version").write_bytes(subprocess.check_output(["git", "-C", HERE, "show", "87ba100f819600d:version"]))
    before = (lo / G["path"]("Patchelf.Elf.PackageObjectReads")).read_text()
    prior = (HERE / "OriginalReader.lean").read_text().split(" := do\n", 1)[1].split("\n\nend", 1)[0]
    assert before.split("def packageObjectReads ", 1)[1].split(" := do\n", 1)[1].split("\n\ndef ", 1)[0] == prior
    base["sources"](up, lo)
    for where, patch in [(lo, PARENT/"concision/state.patch"), (lo, HERE/"product.patch"),
                         (up, PARENT/"concision/proof.patch"), (up, HERE/"proof.patch")]:
        subprocess.run(["patch", "-s", "-p1", "-i", patch], cwd=where, check=True)
    env = G["environment"](sdk, up, lo)
    def compile_(n):
        f = G["source"](n, up, lo)
        root = lo if f.is_relative_to(lo) else up
        name = f.relative_to(root)
        subprocess.run([sdk/"lean", "-j1", "-DwarningAsError=true", "-o",
                        name.with_suffix(".olean"), name], env=env, cwd=root, check=True)
    changed = {"Patchelf.Elf.PackageObjectReads", "Patchelf.CLI.Flags"}
    while True:
        nxt = changed | {n for n, r in GRAPH.items() if changed.intersection(r["imports"])}
        if nxt == changed:
            break
        changed = nxt
    todo = changed | (GRAPH.keys() - base["PRODUCT"].keys())
    if public:
        for n in sorted(todo - changed):
            f = G["source"](n, up, lo)
            if f.is_relative_to(lo):
                continue
            for ext, sha in GRAPH[n]["facets"].items():
                old = (public/G["path"](n)).with_suffix(ext)
                assert G["digest"](old) == sha, n
                shutil.copyfile(old, f.with_suffix(ext))
            todo.remove(n)
    with ThreadPoolExecutor(4) as pool:
        while todo:
            ready = sorted(n for n in todo if todo.isdisjoint(GRAPH[n]["imports"]))
            assert ready
            list(pool.map(compile_, ready))
            todo.difference_update(ready)
    assert G["collect"](sdk, up, lo) == GRAPH
    for n in LAWS:
        shutil.copyfile(HERE / (n+".lean"), up / (n+".lean"))
        compile_(n)
    for n in ("Acquisition", "CachePublication"):
        subprocess.run([sdk/"leanchecker", "--fresh", n], cwd=up, env=env, check=True)
    roots = (*G["ROOTS"], "Acquisition")
    G["collect"].__globals__["ROOTS"] = roots
    allrows = G["collect"](sdk, up, lo)
    laws = json.loads((HERE / "law-bindings.json").read_text())
    assert allrows == GRAPH | laws
    for names, expected_cost in json.loads((HERE / "cost.json").read_text()).items():
        assert G["counts"](allrows, names.split("+")) == expected_cost
    expected = json.loads((HERE / "cases.json").read_text())
    if inputs is None:
        inputs = work / "fixtures"
        inputs.mkdir()
        base["regenerated"](inputs)
        high = runpy.run_path(str(PARENT / "roster-boundary.py"))["high_owner"]
        (inputs/"high").write_bytes(high(inputs/"late"))
        (inputs/"high-early").write_bytes(high(inputs/"early"))
    for n, rec in expected.items():
        src, out = inputs/n, work/(n+".result")
        assert G["digest"](src) == rec["source"]
        cmd = HERE/"SingleCase.lean" if n.startswith("high") else PARENT/"source-proof/RegisteredCase.lean"
        msg = subprocess.check_output([sdk/"lean", "--run", cmd, src, out], cwd=up, env=env, text=True)
        assert msg.strip() == rec["message"] and G["digest"](out) == rec["output"]
        assert G["digest"](src) == rec["source"]
        print(n, msg.strip(), rec["output"], flush=True)
    print("publication", G["counts"](GRAPH, G["ROOTS"]), "with acquisition", G["counts"](allrows, roots))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk", type=Path)
    ap.add_argument("parent_product", type=Path)
    ap.add_argument("--public", type=Path, help="verified unchanged research modules for warm replay")
    ap.add_argument("--inputs", type=Path, help="directory containing the four existing source files")
    args = ap.parse_args()
    with TemporaryDirectory(prefix="enrolled-selective-") as d:
        run(args.sdk.resolve(), args.parent_product.resolve(), args.public, args.inputs, Path(d))
