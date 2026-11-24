"""Check both stopped-row alternatives on an isolated source-pinned editor. Supply Lean/Lake on PATH."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())


def source(ref, mod):
    return subprocess.check_output(["git", "-C", REPO, "show", f"{ref}:editor/proofs/{mod}.lean"], text=True)


def historical(ref):
    parts = (HERE / "comparison.inc").read_text().split("-- Next caller")
    chunks = ["import WheelFile\nopen private away from ForcedGeometry\n"]
    for calc, (mod, ns, name, old, op, repl) in zip(parts, [
        ("ForcedGeometry","ForcedGeometry","certify","oldCertify",None,None),
        ("PathConstruction","FitPath","certify","oldcertify","ForcedGeometry.certify","ForcedGeometry.oldCertify"),
        ("Compound","Wheel","first","oldfirst","FitPath.certify","FitPath.oldcertify"),
        ("WheelFile","Wheel","construct","oldconstruct","← first ","← oldfirst ")], strict=True):
        s = source(ref, mod)
        prefix = s[s.index("open "):s.index("namespace " + ns)]
        prefix = prefix.replace("open private selected_cell scan_list from Editor.DynamicPrefixProof\n", "")
        if mod == "PathConstruction":
            prefix += "open private editedRef names sizeAfter from PathConstruction\n"
        body = s[s.index("def " + name + " ("):s.index("end " + ns)].replace("def " + name, "def " + old, 1)
        if op:
            assert body.count(op) == 1
            body = body.replace(op, repl)
        chunks += [prefix, "namespace " + ns, body, calc.strip(), "end " + ns]
    return "\n".join(chunks) + "\n"


def run(*args, cwd):
    subprocess.run(args, cwd=cwd, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", choices=["5b9db941a", "1707d35e2"])
    parser.add_argument("mode", choices=["row", "once"])
    parser.add_argument("--warm", type=Path, help="copy these Lake caches into the private Git archive")
    parser.add_argument("--print-law", action="store_true")
    args = parser.parse_args()
    if args.print_law and args.ref != "1707d35e2":
        parser.error("the optional-publication theorem requires 1707d35e2")
    with tempfile.TemporaryDirectory(prefix="stopped-compare-") as tmp:
        root = Path(tmp)
        ed = root / "editor"
        proof = ed / "proofs"
        run("git","-C",REPO,"archive","-o",root/"source.tar",args.ref,"editor",cwd=root)
        run("tar","-xf",root/"source.tar",cwd=root)
        if args.warm:
            for sub in [".lake","proofs/.lake"]:
                shutil.copytree(args.warm / sub,ed / sub)
        patches = ["one-row.patch"] + (["read-once.patch"] if args.mode == "once" else [])
        if args.print_law:
            patches.append("print-decision.patch")
        for patch in patches:
            run("patch","-p1","--fuzz=0","-i",HERE / patch,cwd=ed)
        run("lake","build","patchelf",cwd=ed)
        run("lake","build","Audit",cwd=proof)
        run("lake","env","leanchecker","--fresh","Audit",cwd=proof)
        run("lake","env","lean",HERE/"Control.lean",cwd=proof)
        if args.mode == "once":
            (proof/"AllSame.lean").write_text(historical(args.ref))
            run("lake","env","lean","-DwarningAsError=true","-o",".lake/build/lib/lean/AllSame.olean","AllSame.lean",cwd=proof)
            run("lake","env","leanchecker","--fresh","AllSame",cwd=proof)
        if args.print_law:
            import runpy
            print(runpy.run_path(str(HERE/"print-control.py"))["check"](root/"print",ed/".lake/build/bin/patchelf"))
