"""Verify the same complete public assignments on every previously successful input."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = Path(sp.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
COMPACT = REPO / "research/compact-editor"
BASE = "2d92394358b74d9a283dea726c49413d6d17e7d1"
SELECTED = "73d4b4ee6e78c020fb00b45cc14eada2b42e5111"
PREVIOUS = "c653274db5ad91c123de0bff535945066ad2c82b"
DIGEST = "5d9fc6f49bd842b539f0569b330b86af32806cca57ff6b5d76a4f60e1424f523"


def run(*args, cwd=None, env=None):
    sp.run(args, cwd=cwd, env=env, check=True)


def previous(module, rev=PREVIOUS):
    return sp.check_output(["git", "-C", REPO, "show", f"{rev}:editor/proofs/{module}.lean"], text=True)


def historical(folder):
    def save(module, source):
        (folder / (module + ".lean")).write_text(source)

    save("OriginalFrame", previous("Named").replace("Fit.Named", "LegacyFrame"))
    save("OriginalWheel", previous("ProjectedPath").replace("import WheelDirectory", "import ProjectedPath\nopen Wheel")
         .replace("namespace Wheel", "namespace PriorWheel").replace("end Wheel", "end PriorWheel"))
    old = previous("FittingNames").replace("import Named", "import FittingNames\nimport OriginalFrame")
    old = old[:old.index("deriving instance")] + "namespace PriorNix\nopen FitPath\n" + old[old.index("/-- Frame"):]
    save("OriginalNix", old.replace("Fit.Named.frames", "LegacyFrame.frames").replace("end FitPath", "end PriorNix"))

    # Recover the full returning client from Git, abstracting only its one changed call.
    clients = """import WheelInclusion
import WheelFile
import NixPackage
open Editor Header Dynamic FileReading CommandLaw
open private Image Image.objectValues geometryQuery image from Editor.Dynamic
open private finish from PathConstruction
open private wanted from NixPackage
namespace Comparison
"""
    for module, namespace, opened, original, new, end, arg, callee, signature in [
        ("WheelFile", "WheelCall", "Wheel", "construct", "usingPath", "end Wheel", "read", "retainedPath", "Wheel.retainedPath"),
        ("PathConstruction", "FitCall", "FitPath", "fitting", "usingNames", "end FitPath", "read", "fittingNames", "FitPath.fittingNames"),
        ("NixPackage", "NixCall", "NixFixup", "planM", "usingFitting", "/-- Every unchanged", "fit", "FitPath.fitting", "FitPath.fitting"),
    ]:
        source = previous(module)
        assert source == previous(module, BASE)
        body = source.split("def " + original + " ", 1)[1].split(end, 1)[0]
        assert body.count("← " + callee + " ") == 1
        clients += f"namespace {namespace}\nopen {opened}\n"
        if module == "NixPackage":
            clients += next(line for line in source.splitlines() if line.startswith("variable ")) + "\n"
        clients += f"def {new} ({arg} : type_of% @{signature}) " + body.replace("← " + callee + " ", "← " + arg + " ")
        clients += f"end {namespace}\n"
    save("Clients", clients + "end Comparison\n")
    actual = previous("NixPackage").split("def construct ", 1)[1].split("end NixFixup", 1)[0]
    lifted = (HERE / "WholeNix.lean").read_text().split("def nixBefore ", 1)[1].split("theorem nix ", 1)[0]
    assert (lifted.replace("NixFixup.PlanM", "PlanM")
            .replace("NixCall.usingFitting (FitCall.usingNames PriorNix.fittingNames)", "planM").strip() == actual.strip())


def packages(tmp, binary, shared, env):
    forced = COMPACT / "version-interface/source-domain/forced-stage"
    nix = COMPACT / "raw-provider/nix-fixup/multiple"
    run(sys.executable, "-B", forced / "prepare.py", tmp / "wheel", binary)
    run(sys.executable, "-B", forced / "reader-review/permute.py", binary, tmp / "wheel", tmp / "reordered")
    run(sys.executable, "-B", nix / "set_cases.py", tmp / "fits-selected", binary)
    runner = ["lean", f"--load-dynlib={shared}"]
    run(*runner, forced / "reader-review/Readers.lean", cwd=tmp, env=dict(env, WHEEL_INTERLEAVED="1", WHEEL_ORDER_CASES=str(tmp / "reordered")))
    run(*runner, nix / "SetCases.lean", cwd=tmp, env=dict(env, SET_CASES=str(tmp / "fits-selected/set-inputs")))
    src = tmp / "reordered/default-fresh/moved/relocprobe/engine.so"
    debug, out = tmp / "companion.debug", tmp / "debug-output"
    run("objcopy", "--only-keep-debug", src, debug)
    result = sp.run([binary, "--print-rpath", "--set-rpath", "/new", "--output", out, debug], check=True, capture_output=True)
    assert result.stdout == b"" and result.stderr == b"" and debug.read_bytes() == out.read_bytes()
    import runpy
    case = COMPACT / "shared-path-inventory/fitting-private/acquisition/publication/source-case"
    suffix = runpy.run_path(str(case/"two-requests/compare.py"))
    shared_suffix = tmp/"shared-suffix"
    shared_suffix.mkdir()
    suffix["package"](shared_suffix, True)
    source = shared_suffix/"source.so"
    output = shared_suffix/"predicted.so"
    run(*runner, case/"Probe.lean", cwd=tmp, env=dict(env, FIT_ELF=str(source), FIT_PATH="$ORIGIN/new", FIT_RESULT=str(output)))
    ordinary = shared_suffix/"ordinary.so"
    run(binary, "--set-rpath", "$ORIGIN/new", "--output", ordinary, source)
    assert output.read_bytes() == ordinary.read_bytes()
    indices,before,*_ = suffix["inspect"](source)
    after,roles,*_ = suffix["inspect"](output)
    assert indices == after and indices[1] == indices[2] and indices[0]+len(before[0]) == indices[1]+len(before[1])
    assert roles[1:] == before[1:] and (suffix["load"](source),suffix["load"](output)) == (17,29)
    print("shared suffix", indices, "provider 17 -> 29", flush=True)
    run(*runner, HERE / "Debug.lean", cwd=tmp, env=dict(env, DEBUG_CASE=str(debug)))
    run(*runner, HERE / "Bench.lean", cwd=tmp, env=dict(env, BENCH_CASES=str(tmp)))


def replay(tmp, args):
    archive = tmp / "editor.tar"
    run("git", "-C", REPO, "archive", "-o", archive, BASE if args.isolated else SELECTED, "editor")
    run("tar", "-xf", archive, "-C", tmp)
    archive.unlink()
    for patch in (["shared.patch"] if args.isolated else []) + (["retained-window.patch"] if args.fast_window else []):
        run("git", "apply", HERE / patch, cwd=tmp)
    editor = tmp / "editor"
    proof = editor / "proofs"
    if args.batteries:
        packages_dir = proof / ".lake/packages"
        packages_dir.mkdir(parents=True)
        target = packages_dir / "batteries"
        # Local clone avoids network access. All builds stay in the fresh checkout.
        run("git", "clone", "--no-checkout", "--shared", args.batteries.resolve(), target)
        run("git", "-C", target, "checkout", "--detach", "4af7237d146261353907b06a01b6f3fc06cfa067")
        run("git", "-C", target, "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries")
    run("lake", "build", "patchelf", cwd=editor)
    run(proof / "check", cwd=editor)
    run("lake", "build", "Editor:shared", cwd=editor)
    binary = editor / ".lake/build/bin/patchelf"
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    print("native", digest, flush=True)
    if args.check_digest:
        assert digest == (DIGEST if args.isolated else "a26e7d0975e9d561345ae8e84afcd0cadf383669d7f55641f888a0fd65e2809e")

    folder = tmp / "comparison"
    folder.mkdir()
    historical(folder)
    import runpy
    runpy.run_path(str(HERE / "retained.py"))["build"](folder, REPO, PREVIOUS)
    geometry = COMPACT / "version-interface/source-domain/growing-needed/shared-resident/GeometryInclusion.lean"
    shutil.copy(geometry, folder)
    modules = "OriginalFrame OriginalWheel OriginalNix GeometryInclusion Admission NixInclusion WheelInclusion Clients Common WholeFit WholeWheel WholeNix CoreOrder RetainedSource Retained".split()
    paths = [folder, proof / ".lake/build/lib/lean", editor / ".lake/build/lib/lean",
             proof / ".lake/packages/batteries/.lake/build/lib/lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    for module in modules:
        source = folder / (module + ".lean")
        if not source.exists():
            shutil.copy(HERE / source.name, source)
        run("lean", "-DwarningAsError=true", "-DmaxHeartbeats=2000000", "-o", module + ".olean", source.name, cwd=folder, env=env)
    runpy.run_path(str(HERE / "transfer.py"))["build"](folder, REPO, env)
    (folder/"Verification.lean").write_text("import CoreOrder\nimport Retained\nimport PublicPrior\n")
    run("lean", "-o", "Verification.olean", "Verification.lean", cwd=folder, env=env)
    run("leanchecker", "--fresh", "Verification", cwd=folder, env=env)
    statements = folder / "Assumptions.lean"
    statements.write_text("import WholeNix\nimport WholeWheel\nimport Retained\n#print axioms Comparison.qualify\n#print axioms Comparison.fromOriginal\n#print axioms Comparison.nix\n#print axioms Comparison.wheel\n")
    run("lean", statements, cwd=folder, env=env)
    shared = editor / ".lake/build/lib/libelf__editor_Editor.so"
    if args.packages:
        packages(tmp, binary, shared, env)
    if args.installed:
        run(sys.executable, "-B", HERE / "installed.py", tmp / "installed", binary)
        run("lean", f"--load-dynlib={shared}", HERE / "Installed.lean", cwd=tmp, env=dict(env, INSTALLED_CASES=str(tmp / "installed")))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--isolated", action="store_true", help="compare on the original 2d9239435 ordinary implementation")
    p.add_argument("--fast-window", action="store_true", help="apply the optional compiled-window optimization")
    p.add_argument("--packages", action="store_true", help="run the AArch64 fixtures with this Python's auditwheel 6.8.2")
    p.add_argument("--installed", action="store_true", help="run the three installed Nix fixtures")
    p.add_argument("--check-digest", action="store_true", help="require the recorded AArch64 native SHA256")
    p.add_argument("--batteries", type=Path, help="locally cached Batteries git checkout for offline builds")
    with TemporaryDirectory(prefix="patchelf-named-input-") as t:
        replay(Path(t), p.parse_args())
