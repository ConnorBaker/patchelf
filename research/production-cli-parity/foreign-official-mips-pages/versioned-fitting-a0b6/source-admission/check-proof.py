"""Rebuild research leaves against a source-matched production prefix. No native link."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
args.add_argument("--lib", type=Path, required=True, help="matched production .olean library")
args.add_argument("--manifest", type=Path, default=here / "bindings.json.gz")
args.add_argument("--cases", action="store_true", help="run adjacent control driver when provided")
cfg = args.parse_args()
here = cfg.manifest.resolve().parent
sdk, parent = cfg.sdk.resolve(), cfg.lib.resolve()
record = json.loads(gzip.decompress(cfg.manifest.read_bytes()))
retained = set()
if "inherits" in record:
    changes = record
    record = json.loads(gzip.decompress((here / changes["inherits"]).read_bytes()))
    retained = set(record["nodes"]) - set(changes["nodes"])
    record["nodes"].update(changes["nodes"])
    record.update({k: changes[k] for k in ["package"] if k in changes})
nodes = record["nodes"]
sha = lambda b: hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as temp:
    stage = Path(temp)
    src, lib = stage / "src", stage / "lib"
    lib.mkdir()
    env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}", LEAN_PATH=str(lib))
    done = set()
    def check(mod):
        if mod in done:
            return
        n = nodes[mod]
        route = n["route"]
        for dep in n["direct"]:
            check(dep)
        target = Path(*mod.split("."))
        fn, obj = src / target.with_suffix(".lean"), lib / target.with_suffix(".olean")
        fn.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        data = ((here / route["local"]).read_bytes() if "local" in route else
                subprocess.check_output(["git", "show", route["commit"] + ":" + route["path"]], cwd=here))
        assert sha(data) == n["source"], mod
        fn.write_bytes(data)
        donor = parent / target.with_suffix(".olean")
        if ((mod in retained or route.get("commit", "").startswith(record.get("product", "7e6a0ef5"))) and donor.exists() and
                sha(donor.read_bytes()) == n["olean"]):
            for ending in [".olean", ".olean.private", ".olean.server", ".ir"]:
                old = parent / target.with_suffix(ending)
                if old.exists():
                    (lib / target.with_suffix(ending)).symlink_to(old)
        else:
            setup = []
            if record.get("package") and route.get("commit") == record.get("product"):
                header = stage / "module.setup.json"
                header.write_text(json.dumps(dict(name=mod, package=record["package"], isModule=False,
                    importArts={}, plugins=[], dynlibs=[], options={})))
                setup = ["--setup=" + str(header)]
            subprocess.run([sdk / "lean", "-DwarningAsError=true", *setup, "-R", src, "-o", obj, fn],
                           env=env, check=True)
        assert sha(obj.read_bytes()) == n["olean"], mod
        actual = subprocess.check_output([sdk / "lean", "--deps", fn], env=env, text=True)
        direct = {}
        for line in actual.splitlines():
            dep = Path(line)
            if dep.is_relative_to(lib):
                direct[".".join(dep.relative_to(lib).with_suffix("").parts)] = sha(dep.read_bytes())
            else:
                slug = str(dep).split("/lib/lean/")[-1]
                assert record["sdk"][slug] == sha(dep.read_bytes()), slug
        assert direct == n["direct"], mod
        done.add(mod)
    check(record["root"])
    subprocess.run([sdk / "leanchecker", record["root"]], env=env, check=True)
    if cfg.cases:
        subprocess.run(["python3", here / "cases.py", "--lean", sdk / "lean", "--lib", lib], check=True)
    print(len(done), "source/artifact pairs,", sum(len(n["direct"]) for n in nodes.values()), "project bindings")
