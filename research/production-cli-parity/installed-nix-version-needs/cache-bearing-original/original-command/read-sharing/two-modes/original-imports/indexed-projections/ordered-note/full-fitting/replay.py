"""Rebuild the fitting publication graph, optionally reusing a verified source/facet donor."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for option in ["repo", "sdk", "donor", "cli"]:
    parser.add_argument("--" + option, type=Path, required=option in ("repo", "sdk"))
args = parser.parse_args()
repo, sdk = args.repo.resolve(), args.sdk.resolve()
packet = Path(__file__).resolve().parent
parent = packet.parents[1]
command = parent.parents[3]
graph = json.loads(gzip.decompress((packet / "complete.json.gz").read_bytes()))
routes = json.loads((packet / "sources.json").read_text())
historic = json.loads(gzip.decompress((command / "closure.json.gz").read_bytes()))
hist_routes = json.loads(gzip.decompress((command / "source-routes.json.gz").read_bytes()))

def check(file, expected):
    assert hashlib.sha256(file.read_bytes()).hexdigest() == expected, str(file)

def stem(n):
    return Path(*n.split("."))

def git(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", rev + ":" + path])

with tempfile.TemporaryDirectory(prefix="fitting-sections-") as tmp:
    w = Path(tmp)
    src, lib = w / "src", w / "lib"
    lib.mkdir()
    material = (parent / "material.py").read_text()
    if args.cli:
        a = material.index("data=urllib.request.")
        b = material.index("\n", a)
        material = material[:a] + "data=sp.check_output(['git','-C',sys.argv[2],'show','7802da01beb530bf051ab657443f9cd9bc3e1a29:'+f])" + material[b:]
    (w / "material.py").write_text(material)
    subprocess.run(["python3", w / "material.py", repo, str(args.cli or "")], check=True)
    for path in (parent / "src").glob("*.lean"):
        shutil.copyfile(path, src / path.name)
    with tarfile.open(parent / "section-total-evidence.tar.gz") as archive:
        for name, (rev, path, edit) in routes.items():
            if rev == "archive":
                data = archive.extractfile("section-total-source/source/" + path).read()
            elif rev == "self":
                data = (packet / path).read_bytes()
            else:
                data = git(rev, path)
            if edit:
                data = data.replace(b"import Patchelf.CLI.Flags", b"import Patchelf.Elf.Reader")
            (src / stem(name).with_suffix(".lean")).write_bytes(data)
    env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
    def build(name):
        node, path = graph[name], stem(name)
        source = src / path.with_suffix(".lean")
        obj = lib / path.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        check(source, node["source"])
        for dep, key in node["direct"].items():
            check(lib / stem(dep).with_suffix(".olean"), key)
        if args.donor and name not in ("FullFittingSections", "FitSectionCounts"):
            d = args.donor.resolve()
            check(d / "src" / path.with_suffix(".lean"), node["source"])
            df = d / "lib" / path.with_suffix(".olean")
            check(df, node["olean"])
            for file in df.parent.glob(df.stem + ".*"):
                if file.suffix in (".olean", ".private", ".server", ".ir"):
                    os.symlink(file, obj.parent / file.name)
        else:
            flags = []
            production = historic.get(name, {})
            if ".olean.private" in production.get("facets", {}) and (hist_routes[name][1].startswith("lean/") or hist_routes[name][0] == "external-Cli-package"):
                setup = w / (name + ".setup.json")
                setup.write_text(json.dumps(dict(name=name, package="Cli" if hist_routes[name][0] == "external-Cli-package" else "patchelf", isModule=True, importArts={}, plugins=[], dynlibs=[], options={})))
                flags = ["--setup", setup]
            subprocess.run([sdk / "bin/lean", *flags, "-DwarningAsError=true", "-o", obj, path.with_suffix(".lean")], cwd=src, env=env, check=True)
            check(obj, node["olean"])
        direct = subprocess.check_output([sdk / "bin/lean", "--deps", path.with_suffix(".lean")], cwd=src, env=env, text=True).splitlines()
        selected = {'.'.join(Path(p).relative_to(lib).with_suffix("").parts) for p in direct if Path(p).is_relative_to(lib)}
        assert selected == set(node["direct"]), name
    todo, done = set(graph), set()
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        while todo:
            ready = [n for n in todo if graph[n]["direct"].keys() <= done]
            assert ready
            list(pool.map(build, ready))
            done.update(ready)
            todo.difference_update(ready)
    subprocess.run([sdk / "bin/leanchecker", "FullFittingSections"], cwd=lib, env=env, check=True)
print("Verified", len(graph), "modules and", sum(len(n["direct"]) for n in graph.values()), "direct project bindings.")
