"""Rebuild the staged original-command proof on the source-bound a75dad61c lower and replay source controls."""
import argparse
import concurrent.futures
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
from graphlib import TopologicalSorter

args = argparse.ArgumentParser()
for k in ["research", "sdk-bin", "lower"]:
    args.add_argument("--" + k, type=Path, required=True)
args.add_argument("--filtered", action="store_true")
args.add_argument("--success-filter", action="store_true")
a = args.parse_args()
packet = Path(__file__).resolve().parent
evidence = packet / "filtered" if a.filtered or a.success_filter else packet
sources = json.loads((evidence / "routes.json").read_text())
nodes = json.load(gzip.open(evidence / "staged.gz"))
if a.success_filter:
    nodes.update(json.loads((evidence / "success-filter" / "nodes.json").read_text()))
sdk = a.sdk_bin.resolve()
lower = a.lower.resolve()
inputs = ["add-needed-anchor-stripped.2", "add-needed-anchor.2", "ordinary.2", "short", "different", "empty", "invalid"]

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="remove-guard-replay-") as scratch:
    work = Path(scratch) / "proof"
    work.mkdir()
    env = dict(os.environ, PATH=str(sdk) + ":" + os.environ["PATH"], LEAN_PATH=str(work) + ":" + str(lower))
    def edges(f):
        raw = subprocess.check_output([sdk / "lean", "--deps", f], env=env, text=True)
        found = {}
        for line in raw.splitlines():
            op = Path(line)
            for prefix in [work, lower]:
                if prefix in op.parents:
                    mod = ".".join(op.relative_to(prefix).with_suffix("").parts)
                    found[mod] = digest(op)
                    break
        return found
    def lower_node(m):
        r = nodes[m]
        stem = lower.joinpath(*m.split("."))
        assert digest(stem.with_suffix(".lean")) == r["source"], m
        for ext, h in r["facets"].items():
            assert digest(stem.with_suffix(ext)) == h, (m, ext)
        assert edges(stem.with_suffix(".lean")) == r["direct"], (m, "imports")
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(lower_node, set(nodes) - set(sources)))
    for m in TopologicalSorter({m: list(r["direct"]) for m, r in nodes.items()}).static_order():
        if m not in sources:
            continue
        route = sources[m]
        f = work / (m + ".lean")
        if a.success_filter and m in {"Names", "FilteredNames"}:
            data = (evidence / "success-filter" / f.name).read_bytes()
        elif route:
            rev,path,*members = route
            data = subprocess.check_output(["git","-C",a.research,"show",rev+":"+path])
            if members:
                with tarfile.open(fileobj=io.BytesIO(data)) as archive:
                    data = archive.extractfile(members[0]).read()
        else:
            data=(evidence/f.name).read_bytes()
        f.write_bytes(data)
        assert digest(f)==nodes[m]["source"] and edges(f)==nodes[m]["direct"], m
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o",m+".olean",f.name],cwd=work,env=env,check=True)
        for ext,expected in nodes[m]["facets"].items():
            assert digest(f.with_suffix(ext))==expected,(m,ext)
    subprocess.run([sdk/"leanchecker","Staged"],cwd=work,env=env,check=True)
    fixtures=packet.parents[1]/"cross-operations"/"final-guard"/"controls.tar.gz"
    with tarfile.open(fixtures) as arc:
        for name in inputs:
            (work.parent/name).write_bytes(arc.extractfile(name).read())
    subprocess.run(["python3",packet.parent/"Probe.py"],cwd=work.parent,check=True)
    command=work/"Commands.lean"
    command.write_text((packet.parent/"Commands.lean").read_text().replace(',"add-needed-anchor"]',']'))
    subprocess.run([sdk/"lean",command],cwd=work.parent,env=env,check=True)
    cases=["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2","different","short","equal","blocked","invalid","empty"]
    result=subprocess.check_output([sdk/"lean","--run",packet/"StagedCases.lean",*cases],cwd=work.parent,env=env)
    assert result==(evidence/"cases.log").read_bytes()
    print("All original-command bindings and eighteen source dispositions verified.")
