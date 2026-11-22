"""Rebind the state-carrying command and its registered source theorem on a verified transport product."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import runpy
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent / "source-proof"
original = runpy.run_path(str(PROOF / "replay.py"))
G = original["G"]
GRAPH = original["GRAPH"] | json.loads((HERE / "bindings-delta.json").read_text())


def verify(sdk, donor, cases, work, public=None):
    lo, up = work / "lib", work / "upper"
    up.mkdir()
    for name, record in original["PRODUCT"].items():
        f = G["path"](name)
        (lo / f).parent.mkdir(exist_ok=True, parents=True)
        for ext, sha in {".lean": record["source"], **record["facets"]}.items():
            src = (donor / f).with_suffix(ext)
            assert G["digest"](src) == sha, name
            shutil.copyfile(src, (lo / f).with_suffix(ext))
    (work / "version").write_bytes(subprocess.check_output(
        ["git", "-C", HERE, "show", "87ba100f819600d:version"]))
    original["sources"](up, lo)
    for root, patch in [(lo, "state.patch"), (up, "proof.patch")]:
        subprocess.run(["patch", "-s", "-p1", "-i", HERE / patch], cwd=root, check=True)
    env = G["environment"](sdk, up, lo)

    def compile_(name):
        f = G["source"](name, up, lo)
        root = lo if f.is_relative_to(lo) else up
        rel = f.relative_to(root)
        subprocess.run([sdk / "lean", "-j1", "-DwarningAsError=true", "-o",
                        rel.with_suffix(".olean"), rel], cwd=root, env=env, check=True)

    pending = (GRAPH.keys() - original["PRODUCT"].keys()) | {"Patchelf.CLI.Flags", "Patchelf.Main"}
    if public:
        reverse = {"Patchelf.CLI.Flags"}
        while True:
            next_names = reverse | {n for n in GRAPH if reverse.intersection(GRAPH[n]["imports"])}
            if next_names == reverse:
                break
            reverse = next_names
        for name in sorted(pending - reverse):
            f = G["path"](name)
            target = G["source"](name, up, lo)
            if target.is_relative_to(lo):
                continue
            for ext, sha in GRAPH[name]["facets"].items():
                source = (public / f).with_suffix(ext)
                assert G["digest"](source) == sha
                shutil.copyfile(source, target.with_suffix(ext))
            pending.remove(name)
    with ThreadPoolExecutor(4) as jobs:
        while pending:
            ready = sorted(n for n in pending if pending.isdisjoint(GRAPH[n]["imports"]))
            assert ready
            list(jobs.map(compile_, ready))
            pending.difference_update(ready)
    assert G["collect"](sdk, up, lo) == GRAPH
    shutil.copyfile(HERE / "StateMigration.lean", up / "StateMigration.lean")
    compile_("StateMigration")
    subprocess.run([sdk / "leanchecker", "--fresh", "CachePublication"], cwd=up, env=env, check=True)
    subprocess.run([sdk / "leanchecker", "StateMigration"], cwd=up, env=env, check=True)
    for case in cases:
        out = work / (case.name + ".output")
        wanted = json.loads((PROOF / "cases.json").read_text())[G["digest"](case)]["RegisteredCase"]
        run = subprocess.run([sdk / "lean", "--run", PROOF / "RegisteredCase.lean", case, out],
                             env=env, cwd=up, capture_output=True, text=True)
        assert [run.returncode, (run.stdout+run.stderr).strip(), G["digest"](out)] == wanted
    print(G["counts"](GRAPH, G["ROOTS"]))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk", type=Path)
    ap.add_argument("transport_product", type=Path)
    ap.add_argument("cases", nargs="*", type=Path)
    ap.add_argument("--public", type=Path, help="reuse authenticated unrelated proof modules from this flat prefix")
    args = ap.parse_args()
    with TemporaryDirectory(prefix="cache-transport-state-") as d:
        verify(args.sdk.resolve(), args.transport_product.resolve(), [p.resolve() for p in args.cases], Path(d), args.public)
