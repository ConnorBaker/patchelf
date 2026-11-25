"""Rebuild the source theorem, then test its input hypotheses on both GNU originals."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RELEASE = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
BATTERIES = "4af7237d146261353907b06a01b6f3fc06cfa067"
OFFER = "research/compact-editor/debug-source/stopped-view/source-cut/Cuts.lean"
SDK = Path(os.environ.get("LEAN_SDK_BIN", Path.home() / ".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
ENV = os.environ | {"PATH": str(SDK) + ":" + os.environ["PATH"]}


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def check(candidate, native):
    with tempfile.TemporaryDirectory(prefix="patchelf-public-source-") as tmp:
        work = Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(git("archive", RELEASE, "editor"))) as tree:
            tree.extractall(work, filter="data")
        editor = work / "editor"
        proofs = editor / "proofs"
        if candidate:
            patch = (HERE.parent / "construction" / f"{candidate}.patch").read_bytes()
            subprocess.run(["patch", "-s", "-p1"], input=patch, cwd=editor, check=True)
            print("candidate patch", hashlib.sha256(patch).hexdigest(), flush=True)
        pkg = proofs / ".lake/packages/batteries"
        pkg.parent.mkdir(parents=True)
        subprocess.run(["git", "clone", "-q", "--local", "--no-checkout", ROOT / "editor/proofs/.lake/packages/batteries", pkg], check=True)
        subprocess.run(["git", "-C", pkg, "checkout", "-q", BATTERIES], check=True)
        subprocess.run(["git", "-C", pkg, "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries"], check=True)
        def run(*args, **kwargs):
            return subprocess.run(args, cwd=proofs, env=ENV, check=True, **kwargs)
        named = not candidate
        imports = ["+ForcedGeometry", "+Roster", "+FirstPath", "+FileReading"] if named else []
        run("lake", "build", "+OneInput", "+Editor.TerminalRow", "+Editor.DynamicPrefixProof", "+Batteries.Tactic.OpenPrivate", *imports)
        if native is None:
            subprocess.run(["lake", "build", "patchelf"], cwd=editor, env=ENV, check=True)
            native = editor / ".lake/build/bin/patchelf"
        print("native", hashlib.sha256(native.read_bytes()).hexdigest(), flush=True)
        modules = ["PublicDebug", "ResidentName"]
        if named:
            modules.extend(["NamedBody", "NamedGeometry", "NamedFile", "NamedSource"])
        for module in [*modules, "SourceFixture"]:
            shutil.copyfile(HERE / f"{module}.lean", proofs / f"{module}.lean")
        # The existing package checker defines its own main. Compile the unchanged source constructor alone.
        src = git("show", f"{RELEASE}:{OFFER}").split(b"\ndef main (args", 1)[0]
        assert b"private def offer " in src and b"def main" not in src
        (proofs / "SourceOffer.lean").write_bytes(src)
        facets = proofs / ".lake/build/lib/lean"
        for module in modules:
            run("lake", "env", "lean", "-DwarningAsError=true", "-DmaxHeartbeats=1500000", "-o", facets / f"{module}.olean", f"{module}.lean")
            run("lake", "env", "leanchecker", module)
        run("lake", "env", "lean", "-DwarningAsError=true", "-o", facets / "SourceOffer.olean", "SourceOffer.lean")
        print("release", RELEASE, flush=True)
        if named:
            shutil.copyfile(HERE / "NamedFixture.lean", proofs / "NamedFixture.lean")
        has_public_source = named
        def observe(original, named):
            print("named" if named else "renamed", hashlib.sha256(original.read_bytes()).hexdigest(), flush=True)
            suffix = original.with_name("suffix.predicted")
            if has_public_source:
                # Main is imported by the theorem; use #eval with two explicit fixture parameters.
                subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "NamedFixture.lean"], cwd=proofs,
                               env=ENV | {"PATCHELF_FIXTURE": str(original), "PATCHELF_POOL_NAMED": str(int(named)), "PATCHELF_SUFFIX_PREDICTED": str(suffix)}, check=True)
            debug = original.with_name("debug.predicted")
            name = original.with_name("name.predicted")
            run("lake", "env", "lean", "--run", "SourceFixture.lean", original, debug, name, "named" if named else "renamed")
            env = {k:v for k,v in ENV.items() if k != "PATCHELF_DEBUG"}
            requests = [(["--add-debug-tag"], debug), (["--set-rpath", "lib"], name)]
            if has_public_source and named:
                requests.append((["--set-rpath", "ib"], suffix))
            for argv, expected in requests:
                published = original.with_name("in-place")
                shutil.copyfile(original, published)
                p = subprocess.run([native, *argv, published], env=env, capture_output=True)
                if not named and expected == name:
                    assert p.returncode == 1 and b"cannot find section '.dynstr'" in p.stderr and published.read_bytes() == original.read_bytes()
                else:
                    p.check_returncode()
                    assert published.read_bytes() == expected.read_bytes()
                    if argv[0] == "--set-rpath":
                        assert subprocess.check_output([native, "--print-rpath", published], env=env) == argv[1].encode() + b"\n"
                print("in-place", *argv, p.returncode, hashlib.sha256(published.read_bytes()).hexdigest(), flush=True)
            if has_public_source and named:
                # A growing request lies outside the resident-string theorem but the public editor admits it.
                grown = original.with_name("nonresident")
                shutil.copyfile(original, grown)
                subprocess.run([native, "--set-rpath", "uninstalled", grown], env=env, check=True)
                assert subprocess.check_output([native, "--print-rpath", grown], env=env) == b"uninstalled\n"
                print("in-place --set-rpath uninstalled 0", hashlib.sha256(grown.read_bytes()).hexdigest(), flush=True)
        runpy.run_path(str(HERE.parent / "source/replay.py"))["run"](native, observe=observe)
        return hashlib.sha256(native.read_bytes()).hexdigest()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", choices=["splice", "table-first"], help="apply a candidate to the released source")
    parser.add_argument("--native", type=Path, help="override the default freshly built matching native")
    args = parser.parse_args()
    check(args.candidate, args.native and args.native.resolve())
