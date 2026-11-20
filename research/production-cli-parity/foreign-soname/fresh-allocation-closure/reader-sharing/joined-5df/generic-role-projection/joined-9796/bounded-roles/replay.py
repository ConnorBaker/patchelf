"""Rebuild and verify the bounded RUNPATH proof graph using the pinned 9796 baseline."""
import argparse
import concurrent.futures
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

PACKET = Path(__file__).resolve().parent
PRIOR = PACKET.parent / "original-path"
PUBLIC = ["OriginalMeaning", "PathSequenceRecords", "StoredPathRole", "OriginalWitness", "RoleWitness"]
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def facets(lib, name):
    return {ext: digest(lib / (name + ext)) for ext in SUFFIXES if (lib / (name + ext)).is_file()}


def closure(nodes):
    @functools.cache
    def visit(name):
        return {name}.union(*(visit(dep) for dep in nodes[name]["deps"]))
    return visit


def measures(nodes, roots):
    visit = closure(nodes)
    def count(group):
        members = set().union(*(visit(m) for m in group))
        return {owner: [len(part), sum(nodes[m]["physical"] for m in part),
                        sum(nodes[m]["nonblank"] for m in part)]
                for owner in ("production", "research", "Cli")
                for part in [[m for m in members if nodes[m]["owner"] == owner]]}
    return {"roots": {m: count([m]) for m in roots}, "public_union": count(PUBLIC),
            "full_union": count(roots),
            "transitive_pairs": sum(len(visit(m))-1 for m in nodes)}


def read_ledger(f):
    return json.loads(gzip.decompress(f.read_bytes()))


def prior_source(a, m, owner):
    if owner == "production":
        return a.production / "lean" / (m+".lean")
    if owner == "Cli":
        return a.production / "lean/.lake/packages/Cli" / (m+".lean")
    f = PRIOR / "source" / (m+".lean")
    return f if f.exists() else a.shared_stage / (m+".lean")


def input_libs(a, owner):
    if owner == "production":
        return [a.production / "lean/.lake/build/lib/lean"]
    if owner == "Cli":
        return [a.production / "lean/.lake/packages/Cli/.lake/build/lib/lean"]
    return [p for p in (a.prior_objects, a.shared_stage / "olean") if p]


def arguments():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("sdk", "production", "shared-stage", "out"):
        ap.add_argument("--"+key, required=True, type=lambda s: Path(s).resolve())
    ap.add_argument("--prior-objects", type=lambda s: Path(s).resolve())
    ap.add_argument("--cache", type=lambda s: Path(s).resolve(),
                    help="optional completed replay directory, checked transitively before reuse")
    ap.add_argument("--variant", choices=["979","A","B"], default="B")
    return ap.parse_args()


def main():
    a = arguments()
    data = read_ledger(PACKET / (a.variant+".json.gz"))
    prior = read_ledger(PRIOR/"evidence/bindings.json.gz")["nodes"]
    nodes = data["nodes"]
    visit = closure(nodes)
    ancestors = closure(prior)
    sdk, libdir = a.sdk / "bin", a.sdk / "lib/lean"
    check = lambda cmd, **kw: subprocess.check_output(cmd, text=True, **kw)
    assert digest(sdk/"lean") == data["compiler"]
    assert digest(a.production/"lean/.lake/build/bin/patchelf") == data["parent_executable"]
    a.out.mkdir()
    source, lib, logs = [a.out / x for x in ("source", "olean", "logs")]
    for folder in (source, lib, logs):
        folder.mkdir()
    env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    def compile_file(m):
        artifact = lib/(m+".olean")
        log = logs/(m.replace("/",".")+".log")
        artifact.parent.mkdir(exist_ok=True, parents=True)
        expected = nodes[m]
        direct = check([sdk/"lean","--deps",m+".lean"],env=env,cwd=source).splitlines()
        assert [k for k in direct if Path(k).is_relative_to(libdir)] == [
            str(libdir/k) for k in expected["sdk_imports"]], m
        assert [k for k in direct if not Path(k).is_relative_to(libdir)] == [
            str(lib/(dep+".olean")) for dep in expected["deps"]], m
        for dep in visit(m)-{m}:
            assert facets(lib,dep)==nodes[dep]["facets"],(m,dep)
        with log.open("w") as stdout:
            subprocess.run([sdk/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000",
                            "-o",artifact,m+".lean"],cwd=source,env=env,stdout=stdout,
                           stderr=subprocess.STDOUT,check=True)
        assert facets(lib,m)==expected["facets"],m
    cache_rows = {}
    if a.cache:
        assert (a.cache/"result.json").is_file()
        cache_rows = read_ledger(a.cache/"bindings.json.gz")["nodes"]
    cached_ancestors = closure(cache_rows)
    done, fresh = set(), []
    for m, row in nodes.items():
        f = source/(m+".lean")
        f.parent.mkdir(parents=True,exist_ok=True)
        replacement = PACKET / "changes" / a.variant / (m+".lean")
        patch = replacement.with_suffix(".patch")
        original = prior_source(a, m, row["owner"])
        if m in prior:
            assert digest(original) == prior[m]["sha256"], m
        actual = replacement if replacement.exists() else original
        if patch.exists():
            subprocess.run(["patch","--silent","--batch","-o",f,original,patch],check=True)
        else:
            shutil.copyfile(actual, f)
        assert digest(f) == row["sha256"], m
        reusable = (m in prior and visit(m)==ancestors(m) and
                    all(nodes[x]["sha256"]==prior[x]["sha256"] for x in visit(m)))
        possible = input_libs(a, row["owner"]) if reusable else []
        if m in cache_rows and visit(m) == cached_ancestors(m) and all(
                nodes[x] == cache_rows[x] for x in visit(m)):
            possible.insert(0, a.cache/"olean")
        if possible:
            for candidate in possible:
                if facets(candidate,m) == row["facets"]:
                    (lib/m).parent.mkdir(exist_ok=True,parents=True)
                    for ext in row["facets"]:
                        shutil.copyfile(candidate/(m+ext), lib/(m+ext))
                    done.add(m)
                    break
    while todo := nodes.keys()-done:
        ready = sorted(m for m in todo if set(nodes[m]["deps"])<=done)
        assert ready, sorted(todo)
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as workers:
            list(workers.map(compile_file, ready))
        fresh.extend(ready)
        done.update(ready)
    for m, row in nodes.items():
        actual = check([sdk/"lean","--deps",m+".lean"],env=env,cwd=source).splitlines()
        assert [str(Path(p).relative_to(lib).with_suffix("")) for p in actual if Path(p).is_relative_to(lib)]==row["deps"],m
        assert [str(Path(p).relative_to(libdir)) for p in actual if Path(p).is_relative_to(libdir)]==row["sdk_imports"],m
        assert len(actual)==len(row["deps"])+len(row["sdk_imports"]),m
        assert facets(lib,m)==row["facets"],m
    for sdk_import, expected in data["sdk_facets"].items():
        assert facets(libdir,sdk_import.removesuffix(".olean"))==expected,sdk_import
    assert measures(nodes,data["roots"])==data["cost"],"source cost"
    if a.variant=="B":
        output = check([sdk/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000",
                        PACKET/"Audit.lean"],cwd=source,env=env)
        assert output==(PACKET/"audit.txt").read_text(),"joint theorem audit"
        subprocess.run([sdk/"leanchecker","--verbose",*data["kernel_roots"]],cwd=source,env=env,check=True)
    result={"fresh":fresh,"reused":sorted(done-set(fresh)),"cost":data["cost"]}
    shutil.copyfile(PACKET / (a.variant+".json.gz"),a.out/"bindings.json.gz")
    (a.out/"result.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f'{a.variant}: {len(fresh)} rebuilt, {len(done)-len(fresh)} reused; '
          f'{data["cost"]["transitive_pairs"]} transitive dependency pairs verified.')


if __name__=="__main__":
    main()
