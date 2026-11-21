"""Verify provider laws with the frozen ordinary reader, or reuse its verified research prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
BASH = Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")


def verify(sdk, research, lib, record, bindings):
    raw = bindings.read_bytes()
    parent = json.loads(gzip.decompress(raw) if raw.startswith(b"\x1f\x8b") else raw)
    historical = json.loads(gzip.decompress((PARENT / "bindings.json.gz").read_bytes()))
    assert list(parent) == list(historical)
    for name in parent:
        assert all(parent[name][k] == historical[name][k] for k in ("source", "lines", "deps")), name
    def sha(p):
        return hashlib.sha256(p.read_bytes()).hexdigest()
    origins = {n: (lib if n.startswith(("Cli.", "Patchelf.")) else research)
               / Path(*n.split(".")).with_suffix(".lean") for n in parent}
    for name, path in origins.items():
        assert sha(path) == parent[name]["source"], name
        assert sha(path.with_suffix(".olean")) == parent[name]["olean"], name
    reports = {}
    for factored in (False, True):
        with tempfile.TemporaryDirectory(prefix="package-provider-proof-") as scratch:
            work = Path(scratch).resolve()
            env = {**os.environ, "LEAN_PATH": f"{work}:{research}:{lib}", "PATH": f"{sdk}:{os.environ['PATH']}"}
            ledger = dict(parent)
            rewritten = set()
            if factored:
                rewritten.add("RowEdit")
                for name, item in parent.items():
                    if rewritten.intersection(item["deps"]):
                        rewritten.add(name)
                for name in rewritten:
                    shutil.copyfile(origins[name], work / (name + ".lean"))
                sp.run(["patch", "-s", "--fuzz=0", "-p1", "-i", HERE / "tagRows.patch"], cwd=work, check=True)
            new = ["Provider", "UseProvider", "ProviderCases"]
            for name in new:
                p = work / (name + ".lean")
                shutil.copyfile(HERE / p.name, p)
                if factored and name == "Provider":
                    s = p.read_text()
                    first, last = s.index("theorem tagRows"), s.index("/-- The source")
                    p.write_text(s[:first] + s[last:])
            logs = {}
            search = (work, research, lib)
            def module(path):
                return next((".".join(path.relative_to(r).with_suffix("").parts)
                             for r in search if path.is_relative_to(r)), None)
            for name in [*parent, *new]:
                if name in rewritten or name in new:
                    p = work / (name + ".lean")
                    build = sp.run([sdk / "lean", "--root=" + str(work), "-DwarningAsError=true",
                                    "-o", p.with_suffix(".olean"), p], cwd=work, env=env,
                                   text=True, capture_output=True)
                    if build.returncode:
                        sys.stderr.write(build.stdout + build.stderr)
                        build.check_returncode()
                    logs[name] = [line for line in build.stdout.splitlines() if "depends on axioms" in line]
                else:
                    p = origins[name]
                deps = sp.check_output([sdk / "lean", "--deps", p], env=env, cwd=work, text=True)
                project = [Path(row) for row in deps.splitlines() if module(Path(row))]
                edges = [module(path) for path in project]
                assert all(sha(path) == ledger[key]["olean"] for key,path in zip(edges, project, strict=True))
                if name in parent:
                    assert edges == parent[name]["deps"], name
                ledger[name] = {"source": sha(p), "olean": sha(p.with_suffix(".olean")), "deps": edges,
                                "lines": len(p.read_bytes().splitlines())}
            for name in (["SourceBound", "VerifyJoin"] if factored else []) + new:
                sp.run([sdk / "leanchecker", name], env=env, cwd=work, check=True)
            cases = sp.check_output([sdk / "lean", "--run", work / "ProviderCases.lean", BASH],
                                    env=env, cwd=work, text=True).strip()
            def count(*roots):
                seen = set()
                def visit(key):
                    if key not in seen:
                        seen.add(key)
                        for dep in ledger[key]["deps"]:
                            visit(dep)
                for key in roots:
                    visit(key)
                return [len(seen), sum(ledger[key]["lines"] for key in seen),
                        sum(len(ledger[key]["deps"]) for key in seen)]
            reports["factored" if factored else "compatible"] = {
                "parent_bindings_sha256": hashlib.sha256(raw).hexdigest(),
                "bindings": {key: ledger[key] for key in [*sorted(rewritten), *new]},
                "kernel": new + (["SourceBound", "VerifyJoin"] if factored else []),
                "cases": cases, "axioms": {k:v for k,v in logs.items() if v},
                "module_line_edge_counts": {key: count(key) for key in ["Stored","Provider","SourceBound","UseProvider","ProviderCases"]}
                    | {"joined_with_existing_verifier_and_cases": count("UseProvider","VerifyJoin","ProviderCases")}}
    if record:
        record.write_text(json.dumps(reports, indent=2) + "\n")
    for kind, result in reports.items():
        print(kind, result["module_line_edge_counts"], result["cases"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk", type=Path)
    p.add_argument("--lower", type=Path, help="verified parent product prefix to reuse")
    p.add_argument("--rebind-to", type=Path, help="parent build ledger for a fresh product prefix")
    p.add_argument("--prepared", nargs=2, type=Path, metavar=("RESEARCH", "PRODUCT"))
    p.add_argument("--report", type=Path)
    p.add_argument("--bindings", type=Path, default=PARENT / "bindings.json.gz", help="source-verified ledger for a fresh rebind")
    args = p.parse_args()
    if args.prepared:
        verify(args.sdk.resolve(), *[p.resolve() for p in args.prepared], args.report, args.bindings)
    else:
        # The parent replay authenticates sources/facets, kernels and positive/negative cases.
        cmd = [sys.executable, PARENT / "replay.py", args.sdk.resolve()]
        if args.lower:
            cmd.extend(["--lower", args.lower.resolve()])
        if args.rebind_to:
            cmd.extend(["--rebind-to", args.rebind_to.resolve()])
        script = ("import os,subprocess,sys; from pathlib import Path; r,l=os.environ['LEAN_PATH'].split(':'); "
                  "b=Path(r)/'verified-bindings.json'; opt=['--bindings',str(b)] if b.is_file() else []; "
                  "subprocess.run([*sys.argv[1:],'--prepared',r,l,*opt],check=True)")
        cmd.extend(["--with-prefix", sys.executable, "-c", script, sys.executable, HERE / "prove.py", args.sdk.resolve()])
        if args.report:
            cmd.extend(["--report", args.report.resolve()])
        sp.run(cmd, check=True)
