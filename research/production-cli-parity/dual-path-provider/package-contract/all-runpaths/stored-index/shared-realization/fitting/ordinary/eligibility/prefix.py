"""Materialize a fresh 027b module set from pinned sources. Check every original import name."""
import argparse, gzip, hashlib, json, os, subprocess as sp
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor

pin = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
baseline = "research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-027bebb8545b/lower.json.gz"

def digest(f):
    with f.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def materialize(repo, sdk, dest, cli):
    data = sp.check_output(["git", "-C", repo, "show", "2c54e73a9:"+baseline])
    assert hashlib.sha256(data).hexdigest() == "ec25bee36829f8dec48ff0264bf823a5da2ec5040e62e25869e2d22d10dcac17"
    records = json.loads(gzip.decompress(data))
    dest.mkdir()
    version=dest.parent/"version"
    raw=sp.check_output(["git","-C",repo,"show",pin+":version"])
    if version.exists():
        assert version.read_bytes()==raw, "unexpected version resource in prefix parent"
    else:
        version.write_bytes(raw)
    env = os.environ | {"LEAN_PATH": str(dest), "PATH": str(sdk)+":"+os.environ["PATH"]}
    graph = TopologicalSorter({n: set(r["direct"]) for n,r in records.items()})
    graph.prepare()
    def build(n):
        r = records[n]
        p = Path(*n.split(".")).with_suffix(".lean")
        file = dest/p
        file.parent.mkdir(exist_ok=True,parents=True)
        args = [cli,"7802da0:"+str(p)] if n.startswith("Cli.") else [repo,pin+":lean/"+str(p)]
        file.write_bytes(sp.check_output(["git","-C",args[0],"show",args[1]]))
        assert digest(file) == r["source"], n
        sp.run([sdk/"lean","--root="+str(dest),"-DwarningAsError=true","-o",file.with_suffix(".olean"),file],
            cwd=dest,env=env,check=True)
        facets = {ext: digest(file.with_suffix(ext)) for ext in r["facets"]}
        deps = sp.check_output([sdk/"lean","--deps",file],cwd=dest,env=env,text=True).splitlines()
        project = { ".".join(f.relative_to(dest).with_suffix("").parts):digest(f)
                    for f in map(Path,deps) if f.is_relative_to(dest) }
        assert project.keys() == r["direct"].keys(),n
        assert all(result[k]["facets"][".olean"] == v for k,v in project.items()),n
        return n,dict(source=r["source"],direct=project,facets=facets,physical=r["physical"],nonblank=r["nonblank"])
    result = {}
    with ThreadPoolExecutor(max_workers=6) as workers:
        while graph.is_active():
            ready = sorted(graph.get_ready())
            for n,how in workers.map(build,ready):
                result[n] = how
                graph.done(n)
    return result

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ("repo","sdk","dest","cli"):
        ap.add_argument("--"+k,required=True,type=Path)
    a=ap.parse_args()
    print(json.dumps(materialize(a.repo.resolve(),a.sdk.resolve(),a.dest.resolve(),a.cli.resolve()),sort_keys=True))
