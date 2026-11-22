"""Specialize the existing scalar-roster congruence on the frozen joined cache file action."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "selective-roster"
parent = runpy.run_path(str(BASE / "replay.py"))
G = parent["G"]
OLD = parent["GRAPH"] | json.loads((BASE / "law-bindings.json").read_text())
ROOTS = ("Patchelf.Main", "CachePublication", "Acquisition")


def comparison(sdk, public, work, upper, lower, env):
    # Keep the historical implementation only in this separate comparison tier.
    comp = work / "comparison"
    comp.mkdir()
    for ext,sha in {".lean":OLD["ObjectRoster"]["source"], **OLD["ObjectRoster"]["facets"]}.items():
        old = public / ("ObjectRoster"+ext)
        assert G["digest"](old)==sha
        shutil.copyfile(old, comp/old.name)
    original = (public / "ObjectReadFrame.lean").read_text()
    (comp/"PriorFrame.lean").write_text(original.replace("namespace PackageWatch","namespace PriorPackageWatch")
                                          .replace("end PackageWatch","end PriorPackageWatch"))
    shutil.copyfile(HERE/"SameQualifier.lean",comp/"SameQualifier.lean")
    env_cmp = env | {"LEAN_PATH":f"{comp}:{upper}:{lower}"}
    for n in ("PriorFrame","SameQualifier"):
        subprocess.run([sdk/"lean","-j1","-DwarningAsError=true","-o",n+".olean",n+".lean"],cwd=comp,env=env_cmp,check=True)
    subprocess.run([sdk/"leanchecker","SameQualifier"],cwd=comp,env=env_cmp,check=True)


def run(sdk, product, public, inputs, work):
    lower, upper = work / "lib", work / "upper"
    upper.mkdir(parents=True)
    for name, row in OLD.items():
        if name == "ObjectRoster":
            continue
        old = G["source"](name, public, product)
        new = G["source"](name, upper, lower)
        new.parent.mkdir(exist_ok=True, parents=True)
        for ext, sha in {".lean": row["source"], **row["facets"]}.items():
            assert G["digest"](old.with_suffix(ext)) == sha, (name, ext)
            shutil.copyfile(old.with_suffix(ext), new.with_suffix(ext))
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "reader.patch"], cwd=upper, check=True)
    env = G["environment"](sdk, upper, lower)
    changed = {"ObjectReadFrame"}
    while True:
        more = changed | {n for n, r in OLD.items() if changed.intersection(r["imports"])}
        if more == changed:
            break
        changed = more
    pending = changed.copy()

    def compile_(n):
        subprocess.run([sdk/"lean", "-j1", "-DmaxHeartbeats=200000", "-DwarningAsError=true", "-o",
                        n+".olean", n+".lean"], cwd=upper, env=env, check=True)
    with ThreadPoolExecutor(3) as pool:
        while pending:
            ready = sorted(n for n in pending if pending.isdisjoint(OLD[n]["imports"]))
            assert ready
            list(pool.map(compile_, ready))
            pending.difference_update(ready)
    G["collect"].__globals__["ROOTS"] = ROOTS
    graph = G["collect"](sdk, upper, lower)
    assert set(graph) == OLD.keys() - {"ObjectRoster"}
    assert {n for n in graph if graph[n] != OLD[n]} <= changed
    delta = {n:r for n,r in graph.items() if r != OLD[n]}
    costs = {"+".join(rs): [G["counts"](OLD, rs), G["counts"](graph, rs)] for rs in [
        (ROOTS[0],), (ROOTS[0], "CacheFileSource"), ROOTS[:2], ROOTS, ("ObjectReadFrame",)]}
    result = {"reverse":sorted(changed), "delta":delta, "costs":costs}
    snapshot = HERE / "receipt.json"
    if snapshot.exists():
        assert json.loads(snapshot.read_text()) == result
    (work/"measured.json").write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    def kernel(name):
        subprocess.run([sdk/"leanchecker", "--fresh", name], env=env, cwd=upper, check=True)
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(kernel, ("CachePublication","Acquisition")))
    comparison(sdk, public, work, upper, lower, env)
    cases = json.loads((BASE/"cases.json").read_text())
    for name, rec in cases.items():
        src, dst = inputs/name, work/(name+".result")
        assert G["digest"](src)==rec["source"]
        driver = BASE/"SingleCase.lean" if name.startswith("high") else BASE.parent/"source-proof/RegisteredCase.lean"
        output = subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",driver,src,dst], env=env,cwd=upper,text=True)
        assert [output.strip(),G["digest"](src),G["digest"](dst)]==[rec["message"],rec["source"],rec["output"]]
        print(name,output.strip(),rec["output"],flush=True)
    subprocess.run([sdk/"lean","-DwarningAsError=true","--run", HERE/"CheckPublished.lean",
                    *(work/(name+".result") for name in cases)], env=env, cwd=upper, check=True)
    print(json.dumps(costs))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("sdk","product","public","inputs"):
        ap.add_argument(n,type=Path)
    a=ap.parse_args()
    with TemporaryDirectory(prefix="erased-object-congruence-") as d:
        run(a.sdk.resolve(),a.product.resolve(),a.public.resolve(),a.inputs.resolve(),Path(d))
