"""Rebuild the affected ordinary product and proof, then run the pinned comparison."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
priority = here.parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
base = "6ea77debd08e3bb03e06211d71ec5c366022748e"
fixed = "5201dd473d80cde81773c292e5e9f24ed926f538:research/production-cli-parity/nix-occupied-version-slot/interior-application/FixedRead.lean"
leaves = ["Patchelf.Elf.BootstrapPrefix", "Patchelf.CLI.Flags", "Patchelf.Main", "FixedWindows", "LoadLicense"]


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def verify(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"invalid binding for {path}")


def module(name):
    return Path(*name.split("."))


def git_source(spec):
    return subprocess.check_output(["git","-C",repo,"show",spec])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ["sdk","product6ea","original","provider"]:
        ap.add_argument(key, type=lambda s: Path(s).resolve())
    a = ap.parse_args()
    records = read(priority/"bindings.json.gz")
    graph = (read(priority.parent.parent/"bindings.json.gz")["graph"] |
             read(priority.parent/"reverse.json.gz")["reverse"] |
             read(priority.parent/"prefix-bindings.json.gz")["trial"] |
             records["priority"]["changes"] | records["stops"]["changes"])
    reach = set()
    def visit(name):
        if name not in reach:
            reach.add(name)
            for dep in graph[name]["direct"]:
                visit(dep)
    visit("Patchelf.Main")
    assert len(reach) == 146
    expected = json.loads((here/"reverse.json").read_bytes())
    with tempfile.TemporaryDirectory(prefix="elf-load-license-") as tmp:
        d = Path(tmp)
        w = d/"product"
        proof = d/"proof"
        proof.mkdir()
        for name in sorted(reach):
            rel = module(name)
            row = graph[name]
            for ext,h in {".lean":row["source"], **row["facets"]}.items():
                src = a.product6ea/rel.with_suffix(ext)
                verify(src,h)
                f = w/rel.with_suffix(ext)
                f.parent.mkdir(parents=True,exist_ok=True)
                if name not in leaves or ext == ".lean":
                    shutil.copyfile(src,f)
        (d/"version").write_bytes(git_source(f"{base}:version"))
        subprocess.run(["patch","-s","-p2","-i",here/"product.patch"],cwd=w,check=True)
        old = git_source(fixed).decode()
        body = old[old.index("namespace ApplicationRead"):old.index("def watched ")]
        (proof/"FixedWindows.lean").write_text("import Patchelf.Elf.BootstrapPrefix\nopen Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded\n"+body+"end ApplicationRead\n")
        shutil.copyfile(here/"LoadLicense.lean",proof/"LoadLicense.lean")
        env = dict(os.environ, LEAN_PATH=f"{proof}:{w}", PATH=f"{a.sdk}:{os.environ['PATH']}")
        for name in leaves:
            loc = w if name in reach else proof
            rel = module(name)
            verify(loc/rel.with_suffix(".lean"),expected[name][".lean"])
            subprocess.run([a.sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel.with_suffix(".lean")],cwd=loc,env=env,check=True)
            for ext,h in expected[name].items():
                verify(loc/rel.with_suffix(ext),h)
        def check_deps(name):
            text = subprocess.check_output([a.sdk/"lean","--deps",module(name).with_suffix(".lean")],cwd=w,env=env,text=True)
            deps = [".".join(p.relative_to(w).with_suffix("").parts) for s in text.splitlines()
                    if (p := Path(s)).is_relative_to(w)]
            assert set(deps) == set(graph[name]["direct"]),name
            return len(set(deps))
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            assert sum(pool.map(check_deps,reach)) == 342
        for name in ["Patchelf.Main","LoadLicense"]:
            subprocess.run([a.sdk/"leanchecker","--fresh",name],cwd=proof,env=env,check=True)
        subprocess.run([a.sdk/"lean","-DwarningAsError=true",here/"Audit.lean"],cwd=proof,env=env,check=True)
        out = subprocess.check_output([sys.executable,"-B",here/"cases.py",a.sdk,w,a.original,a.provider])
        assert json.loads(out) == json.loads((here/"results.json").read_bytes())
        print("146 modules, 342 edges, 9 ordinary comparisons reproduced")


if __name__ == "__main__":
    main()
