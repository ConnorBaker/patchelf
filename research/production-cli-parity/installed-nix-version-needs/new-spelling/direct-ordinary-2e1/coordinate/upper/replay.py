"""Verify the selected caller against one compiler artifact tree and recompile designated leaves."""
import argparse
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "imports", "cli", "out"):
    p.add_argument("--"+name, type=Path, required=True)
p.add_argument("--fresh", action="append", default=[])
a = p.parse_args()
sdk, donor, cli, out = (getattr(a,n).resolve() for n in ("sdk","imports","cli","out"))
packet = Path(__file__).resolve().parent
rows = json.load(gzip.open(packet/"after-graph.json.gz","rt"))
sources = json.load(gzip.open(packet/"research-sources.json.gz","rt"))
out.mkdir(parents=True,exist_ok=False)
lib, src = out/"lib", out/"src"
lib.mkdir()
src.mkdir()
env = dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk/"bin")+os.pathsep+os.environ["PATH"])

@cache
def git(spec):
    return subprocess.check_output(["git","show",spec],cwd=packet)
@cache
def pool(spec):
    return json.loads(gzip.decompress(git(spec)))
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

subprocess.run(["python3",packet.parent/"comparison/project.py",out/"generated"],cwd=packet,check=True)
pending, finished = set(rows), {}
assert set(a.fresh) <= pending
while pending:
    ready = sorted(n for n in pending if rows[n]["dependencies"].keys() <= finished.keys())
    if not ready:
        raise ValueError("Unresolved imports")
    for n in ready:
        r = rows[n]; rel = Path(*n.split(".")); f = src/rel.with_suffix(".lean")
        f.parent.mkdir(parents=True,exist_ok=True)
        if r["category"] == "product":
            contents = git("5df9b2da:lean/"+str(rel.with_suffix(".lean")))
        elif r["category"] == "Cli":
            contents = (cli/rel.with_suffix(".lean")).read_bytes()
        else:
            spec = sources[n]
            if spec == "generated":
                contents = (out/"generated"/"CoordinateComparison.lean").read_bytes()
            elif "#" in spec:
                spec, key = spec.split("#",1); contents = pool(spec)[key].encode()
            else:
                contents = git(spec)
        f.write_bytes(contents)
        assert digest(f) == r["sourceSha"], n
        args = [sdk/"bin/lean","--deps",f]
        actual, frontier = {}, {}
        for x in map(Path,subprocess.check_output(args,cwd=src,env=env,text=True).splitlines()):
            if x.is_relative_to(sdk): frontier[str(x.relative_to(sdk))] = digest(x)
            else: actual[".".join(x.relative_to(lib).with_suffix("").parts)] = digest(x)
        assert (actual,frontier) == (r["dependencies"],r["sdk"]), n
        output = lib/rel.with_suffix(".olean");output.parent.mkdir(parents=True,exist_ok=True)
        fresh = n in a.fresh or any(finished[m] for m in actual)
        if fresh:
            subprocess.run([sdk/"bin/lean","-j1","-DwarningAsError=true","-o",output,f.relative_to(src)],
                           cwd=src,env=env,check=True)
        for suffix, h in r["facets"].items():
            facet = output.with_suffix(suffix)
            if not fresh:
                facet.symlink_to(donor/rel.with_suffix(suffix))
            assert digest(facet) == h, (n,suffix)
        finished[n]=fresh;pending.remove(n)
for root in ("AtAfter","ModePublication"):
    subprocess.run([sdk/"bin/leanchecker",root],env=env,cwd=src,check=True)
print(json.dumps({"verified":len(rows),"rebuilt":[n for n,v in finished.items() if v],"kernels":["ModePublication","AtAfter"]}))
