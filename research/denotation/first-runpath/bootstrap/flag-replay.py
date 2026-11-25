"""Replay the original-file law and the same public flag command with copied table storage."""
import argparse
import io
import json
import os
import runpy
import shutil
import subprocess
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE / "replay.py"))
REPO, SRC = prior["REPO"], "10bfd8e4e809cff2f68263ddd231ad6f2e920dca"
SDK = Path.home() / ".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"
ENV = {"PATH": str(SDK) + ":" + os.defpath, "HOME": str(Path.home()), "LC_ALL": "C"}


def run(*args, cwd, check=True, env=ENV):
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=1200)
    if check and result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result


def test(work, fresh):
    kernel = ["leanchecker"] + (["--fresh"] if fresh else [])
    receipt = json.loads((HERE / "result.json").read_text())
    archive = subprocess.check_output(["git", "-C", REPO, "archive", SRC, "editor"])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tree:
        tree.extractall(work, filter="data")
    editor = work / "editor"
    cached = REPO / "editor/proofs/.lake/packages/batteries"
    batteries = editor / "proofs/.lake/packages/batteries"
    batteries.parent.mkdir(parents=True)
    run("git", "clone", "--quiet", "--no-hardlinks", cached, batteries, cwd=work)
    run("git", "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries", cwd=batteries)
    run("lake", "-d", "proofs", "build", "+FlagFile", "+FileReading", cwd=editor)
    run("lake", "build", "patchelf", cwd=editor)
    tool = editor / ".lake/build/bin/patchelf"
    assert prior["sha"](tool) == receipt["lean"]
    env = ENV | {"LEAN_PATH": os.pathsep.join(str(p) for p in [
        work, editor / "proofs/.lake/build/lib/lean", editor / ".lake/build/lib/lean", batteries / ".lake/build/lib/lean"])}
    shutil.copy(HERE / "FlagSource.lean", work / "FlagSource.lean")
    run("lean", "-DwarningAsError=true", "-o", "FlagSource.olean", "FlagSource.lean", cwd=work, env=env)
    run(*kernel, "FlagSource", cwd=work, env=env)
    loader, guest, prediction = work / "ld", work / "observer", work / "prediction"
    run("cc", "-Wall", "-Wextra", "-Werror", "-O2", HERE / "reader.c", "-Wl,--dynamic-linker," + str(loader), "-o", guest, cwd=work)
    model = work / "control" / prior["LOADER"].name
    model.parent.mkdir()
    prior["freestanding"](model)
    assert prior["sha"](model) == receipt["same_soname"]
    for name, src in [("freestanding", model), ("glibc", prior["LOADER"])]:
        (work / "Instance.lean").write_text("import FlagSource\n#eval predict " + json.dumps(str(src)) +
                                            " " + json.dumps(str(prediction)) + "\n")
        run("lean", "Instance.lean", cwd=work, env=env)
        assert prior["sha"](prediction) == receipt["edits"]["lean/flags"][name]["sha"]
    digest = prior["sha"](prediction)
    for keep in ([], ["--no-clobber-old-sections"]):
        shutil.copy2(prior["LOADER"], loader)
        run(tool, *keep, "--no-default-lib", loader, cwd=work)
        assert digest == prior["sha"](loader) == receipt["edits"]["lean/flags"]["glibc"]["sha"]
        assert "DT_FLAGS_1" in prior["observe"](loader, guest)
    # Evaluate the change with the ordinary Main, and check what the registered precondition predicted.
    patch = HERE / "flag-move.patch"
    run("patch", "-p1", "-i", patch, cwd=work)
    run("lake", "build", "patchelf", cwd=editor)
    info = {"selected": receipt["lean"], "original_certificate_prediction": digest,
            "candidate": prior["sha"](tool), "patch": prior["sha"](patch), "results": {}}
    for label, flags in [("plain", []), ("kept", ["--no-clobber-old-sections"]),
                         ("kept_joint", ["--no-clobber-old-sections", "--set-rpath", prior["REQUEST"]])]:
        shutil.copy2(prior["LOADER"], loader)
        run(tool, *flags, "--no-default-lib", loader, cwd=work)
        seen = prior["observe"](loader, guest)
        info["results"][label] = {"sha256": prior["sha"](loader), "live": seen}
        if label == "plain":
            assert prior["sha"](loader) == digest and "DT_FLAGS_1" in seen
        else:
            assert seen[0] == receipt["original"][0] and seen[1].split()[3] == "0x801"
            assert seen[1].split()[4] == (prior["REQUEST"] if label == "kept_joint" else "(absent)")
    assert info["results"]["kept"]["sha256"] != digest
    for kind, source in [("glibc", prior["LOADER"]), ("freestanding", model)]:
        original = source.read_bytes()
        dyn, = [row for row in prior["header_rows"](original) if row[0] == 2]
        at, size = dyn[2], dyn[5]
        for kept in (False, True):
            shutil.copy2(source, loader)
            args = (["--no-clobber-old-sections"] if kept else []) + ["--no-default-lib"]
            run(tool, *args, loader, cwd=work)
            changed = loader.read_bytes()
            before = prior["sha"](loader)
            run(tool, *args, loader, cwd=work)
            assert prior["sha"](loader) == before
            same = original[at:at+size] == changed[at:at+size]
            consumer = prior["observe"](loader, guest) if kind == "glibc" else run(loader, cwd=work, check=False).returncode
            info["results"][kind + ("/kept" if kept else "/plain")] = {
                "original_table_bytes_retained": same, "repeat_same_file": True, "consumer": consumer, "sha256": before}
            assert same == kept
            if kind == "freestanding":
                assert consumer == (40 if kept else 42)
    law = HERE / "flag-law.patch"
    run("patch", "-p1", "-i", law, cwd=work)
    run("lake", "-d", "proofs", "build", "+FlagFile", cwd=editor)
    run("lake", "-d", "proofs", "env", *kernel, "FlagFile", cwd=editor)
    info["restricted_law_patch"] = prior["sha"](law)
    return info


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="also kernel-recheck every imported declaration")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-compiled-flags-") as directory:
        print(json.dumps(test(Path(directory), args.fresh), indent=2))
