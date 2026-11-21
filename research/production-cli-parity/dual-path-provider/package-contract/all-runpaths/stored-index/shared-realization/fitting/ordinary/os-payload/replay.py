"""Recompile the OS publication law and exercise its five actual package inputs."""
import argparse
import gzip
import hashlib
import json
import os
import re
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from cases import cases

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=here, text=True).strip())
historical = "research/production-cli-parity/ordinary-print-rpath/joint-elected/ordered-os-payloads/evidence/slice-reuse/OSPathFrame.lean"
record = here / "bindings.json.gz"
fresh = ("OSPathFrame", "PayloadOn", "FittedPayload", "PayloadCase", "ExistingTrace")
facets = (".olean", ".olean.private", ".olean.server", ".ir")

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def relative(name):
    return Path(*name.split(".")).with_suffix(".lean")

def resolve(name, roots):
    rel = relative(name)
    return next(root / rel for root in roots if (root / rel).is_file())

def census(lean, roots, env):
    graph = {}
    def visit(name):
        if name in graph:
            return
        src = resolve(name, roots)
        deps = []
        for path in subprocess.check_output([lean, "--deps", src], env=env, text=True).splitlines():
            loc = Path(path).resolve()
            for root in roots:
                if loc.is_relative_to(root):
                    dep = ".".join(loc.relative_to(root).with_suffix("").parts)
                    assert loc == resolve(dep, roots).with_suffix(".olean")
                    deps.append(dep)
                    visit(dep)
                    break
        lines = src.read_bytes().splitlines()
        graph[name] = {"source": sha(src), "physical": len(lines), "nonblank": sum(bool(x.strip()) for x in lines),
            "facets": {ext: sha(src.with_suffix(ext)) for ext in facets if src.with_suffix(ext).is_file()},
            "direct": deps}
    for name in fresh:
        visit(name)
    return graph

def blob(commit, path):
    return subprocess.check_output(["git", "-C", repo, "show", commit + ":" + path])

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk", type=Path)
    p.add_argument("--bash", type=Path, required=True)
    p.add_argument("--lower", type=Path, help="optional source-bound product module prefix")
    p.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    a = p.parse_args()
    sdk, bash = a.sdk.resolve(), a.bash.resolve()
    expected = json.loads(gzip.decompress(record.read_bytes()))
    if not a.inside:
        command = [sys.executable, "-B", here.parent / "replay.py", sdk, "--bash", bash]
        with tempfile.TemporaryDirectory(prefix="os-payload-parent-record-") as tmp:
            if a.lower:
                parent_record = Path(tmp) / "product.json"
                parent_record.write_text(json.dumps({name: dict(source=row["source"], facets=row["facets"],
                    direct={dep: expected[dep]["facets"][".olean"] for dep in row["direct"]})
                    for name, row in expected.items() if name.startswith(("Patchelf.", "Cli."))}))
                command += ["--lower", a.lower.resolve(), "--rebind-to", parent_record]
            subprocess.run(command + ["--with-prefix", sys.executable, "-B", Path(__file__).resolve(),
                sdk, "--bash", bash, "--inside"], check=True)
        return
    parent = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep)]
    assert len(parent) == 2
    with tempfile.TemporaryDirectory(prefix="os-payload-proof-") as tmp:
        work = Path(tmp).resolve()
        roots = [work, *parent]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), PATH=str(sdk) + os.pathsep + os.environ["PATH"])
        def run(*args):
            subprocess.run(args, cwd=work, env=env, check=True)
        for name, row in expected.items():
            if name in fresh or not any((root / relative(name)).is_file() for root in parent):
                f = work / relative(name)
                f.parent.mkdir(parents=True, exist_ok=True)
                if name == "OSPathFrame":
                    f.write_bytes(blob("3da3fe8c8", historical))
                elif name in fresh:
                    shutil.copyfile(here / f.name, f)
                else:
                    assert name.startswith("Patchelf.")
                    f.write_bytes(blob("027bebb85", "lean/" + relative(name).as_posix()))
                assert sha(f) == row["source"]
                run(sdk / "lean", "--root=" + str(work), "-DwarningAsError=true", "-o", f.with_suffix(".olean"), f)
        actual = census(sdk / "lean", roots, env)
        assert actual.keys() == expected.keys()
        bound = json.loads((parent[0] / "verified-bindings.json").read_text())
        for name, row in actual.items():
            old = expected[name]
            assert all(row[k] == old[k] for k in ("source", "physical", "nonblank", "direct")), name
            if name in bound:
                assert row["facets"][".olean"] == bound[name]["olean"], name
            elif resolve(name, roots).is_relative_to(parent[1]):
                assert row["facets"] == old["facets"], name
            else:
                assert resolve(name, roots).is_relative_to(work), name
        for name in fresh:
            run(sdk / "leanchecker", name)
        audit = subprocess.check_output([sdk / "lean", "-DwarningAsError=true", here / "OwnedAudit.lean"],
            env=env, cwd=work, text=True)
        counts = dict(Counter(re.findall(r"^Owned (\w+) ", audit, re.M)))
        axioms = sorted({ax.strip() for group in re.findall(r"depends on axioms: \[([^\]]+)\]", audit)
            for ax in group.split(",")})
        assert {"modules": counts, "axioms": axioms} == json.loads((here / "audit.json").read_text())
        # cases uses the current process's module search path for lean --run.
        os.environ["LEAN_PATH"] = env["LEAN_PATH"]
        assert cases(sdk / "lean", work / "PayloadCase.lean", bash) == json.loads((here / "cases.json").read_text())
        print(f"Verified {len(expected)} modules, five kernels, 80 owned declarations and five actual fitting inputs.")

if __name__ == "__main__":
    main()
