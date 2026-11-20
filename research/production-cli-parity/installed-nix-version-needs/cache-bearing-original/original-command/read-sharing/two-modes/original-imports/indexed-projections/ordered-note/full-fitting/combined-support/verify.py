"""Check one source-bound fitting proof against its exact 45f65e969 parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def module_path(name):
    return Path(*name.split("."))

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--sdk", required=True, type=Path)
    p.add_argument("--cli", required=True, type=Path)
    p.add_argument("--base", type=Path, help="Previously reconstructed exact parent src/lib")
    p.add_argument("--fixtures", type=Path, help="Directory containing cli-cached and lib-cached")
    a = p.parse_args()
    repo, sdk = a.repo.resolve(), a.sdk.resolve()
    packet = Path(__file__).resolve().parent
    parent = packet.parent
    expected = json.loads(gzip.decompress((packet/"manifest.json.gz").read_bytes()))
    parent_graph = json.loads(gzip.decompress((parent/"complete.json.gz").read_bytes()))
    with tempfile.TemporaryDirectory(prefix="combined-sections-") as work:
        w = Path(work)
        if a.base:
            base = a.base.resolve()
        else:
            base = w/"baseline"
            base.mkdir()
            script = (parent/"replay.py").read_text()
            # Its original runner removes the parent immediately after verification.
            # Keep the same temporary parent alive through its final proof consumers.
            key = 'with tempfile.TemporaryDirectory(prefix="fitting-sections-") as tmp:'
            assert script.count(key) == 1
            script = script.replace(key, "with __import__('contextlib').nullcontext("+repr(str(base))+") as tmp:")
            script = "__file__="+repr(str(parent/"replay.py"))+"\n"+script
            wrapper = w/"parent.py"
            wrapper.write_text(script)
            subprocess.run([sys.executable,wrapper,"--repo",repo,"--sdk",sdk,"--cli",a.cli.resolve()],check=True)
        lib, src = base/"lib",base/"src"
        overlay = w/"added"
        overlay.mkdir()
        env = dict(os.environ,LEAN_PATH=f"{overlay}:{lib}",PATH=f"{sdk}/bin:{os.environ['PATH']}")
        def dependencies(path, cwd):
            deps = subprocess.check_output([sdk/"bin/lean","--deps",path],cwd=cwd,env=env,text=True).splitlines()
            selected = {}
            for d in map(Path,deps):
                for root in (overlay,lib):
                    if d.is_relative_to(root):
                        selected[".".join(d.relative_to(root).with_suffix("").parts)] = sha(d)
                        break
            return selected
        for n, row in parent_graph.items():
            path = module_path(n)
            assert sha(src/path.with_suffix(".lean")) == row["source"], n
            assert sha(lib/path.with_suffix(".olean")) == row["olean"], n
            assert dependencies(path.with_suffix(".lean"),src) == row["direct"], n
        for n in expected["order"]:
            row = expected["new"][n]
            route = row["route"]
            if route[0] == "local":
                data = (packet/route[1]).read_bytes()
            else:
                data = subprocess.check_output(["git","-C",repo,"show",route[0]+":"+route[1]])
            path, obj = overlay/(n+".lean"),overlay/(n+".olean")
            path.write_bytes(data)
            assert sha(path) == row["source"], n
            assert dependencies(path.name,overlay) == row["direct"], n
            subprocess.run([sdk/"bin/lean","-DwarningAsError=true","-o",obj,path.name],cwd=overlay,env=env,check=True)
            assert sha(obj) == row["olean"], n
        subprocess.run([sdk/"bin/leanchecker","NormalSectionPrefix"],cwd=overlay,env=env,check=True)
        probe = "ProviderIndex"
        (overlay / (probe + ".lean")).write_bytes((packet / (probe + ".lean")).read_bytes())
        assert dependencies(probe + ".lean", overlay) == {"ProducedSections": expected["new"]["ProducedSections"]["olean"]}
        subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", probe + ".olean", probe + ".lean"],
                       cwd=overlay, env=env, check=True)
        subprocess.run([sdk / "bin/leanchecker", probe], cwd=overlay, env=env, check=True)
        subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "--run", packet / "RuntimeTrailer.lean"],
                       cwd=overlay, env=env, check=True)
        if a.fixtures:
            pairs = [(a.fixtures/"cli-cached","3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25"),
                     (a.fixtures/"lib-cached","36a0ece641ac6dbead2adb0c67937d71c3778aa5bfc2dc74d51f310f6906b7ff")]
            for file,h in pairs:
                assert sha(file)==h
            output = subprocess.check_output([sdk/"bin/lean","--run","FittingRootCases.lean",*(x.resolve() for x,_ in pairs)],env=env,cwd=overlay)
            assert output == (packet/"root-cases.log").read_bytes()
        print(f"Verified {len(parent_graph)} parent modules, {len(expected['new'])} added modules, and final kernel replay.")

if __name__ == "__main__":
    main()
