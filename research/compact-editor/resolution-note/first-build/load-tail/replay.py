"""Run the cold ordinary comparison, original-source construction and Lean kernel check."""

from pathlib import Path
import hashlib
import io
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(
    subprocess.check_output(
        ["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True
    ).strip()
)
PIN = "78b0b97facd9d0bc983b895e70ba3f2650751417"
OLD = "c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a"
NEW = "29f10ee938f99775091e3cfd86ba717a165d5caa0abad7cfe7043edafd455e42"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract_comparison(before, after):
    result = (HERE / "Acceptance.lean.in").read_text()
    for marker, text, name in (
        ("previous", before, "oldInsert"),
        ("selected", after, "candidateInsert"),
    ):
        part = text[text.index("private def insert ") : text.index("\ndef stale")]
        result = result.replace(
            "-- @" + marker + "-insert",
            part.replace("private def insert ", "private def " + name + " "),
        )
    part = before[
        before.index("private def checked") : before.index("\ntheorem publish_reads")
    ]
    part = part.replace("private def checked", "private def oldChecked").replace(
        "← insert src", "← oldInsert src"
    )
    return result.replace(
        "-- @previous-publish",
        part.replace("def publish ", "def oldPublish ").replace(
            "<$> checked src", "<$> oldChecked src"
        ),
    )


def replay(w):
    def run(*args, cwd=w, env=None):
        subprocess.run(args, cwd=cwd, env=env, check=True)

    archive = subprocess.check_output(["git", "-C", ROOT, "archive", PIN, "editor"])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(w, filter="data")
    editor = w / "editor"
    source = editor / "Editor/ResolutionNote.lean"
    before = source.read_text()
    binary = editor / ".lake/build/bin/patchelf"
    run("lake", "build", cwd=editor)
    assert digest(binary) == OLD
    shutil.copyfile(binary, w / "released")
    (w / "released").chmod(0o755)
    for name in ("candidate", "test"):
        run("git", "apply", HERE / (name + ".patch"))
    run("lake", "build", cwd=editor)
    assert digest(binary) == NEW
    batteries = editor / "proofs/.lake/packages/batteries"
    donor = ROOT / "editor/proofs/.lake/packages/batteries"
    if (donor / ".git").exists():
        batteries.parent.mkdir(parents=True)
        run("git", "clone", "--quiet", "--local", donor, batteries)
        run(
            "git",
            "-C",
            batteries,
            "checkout",
            "--quiet",
            "4af7237d146261353907b06a01b6f3fc06cfa067",
        )
        run(
            "git",
            "-C",
            batteries,
            "remote",
            "set-url",
            "origin",
            "https://github.com/leanprover-community/batteries",
        )
    run(editor / "proofs/check")
    sys.path.insert(0, str(editor / "tests"))
    import comparison

    # Its C++ builder reads the pinned Git objects from the repository.
    comparison.__file__ = str(ROOT / "editor/tests/comparison.py")
    test = w / "target"
    test.mkdir()
    upstream = comparison.upstream(test)
    comparison.resolution_note.check(
        upstream, binary, test, comparison.run, comparison.sections
    )

    proof = w / "external"
    proof.mkdir()
    # Only the external proof uses the larger bound on the table decoder.
    directory = proof / "WheelDirectory.lean"
    shutil.copyfile(editor / "proofs/WheelDirectory.lean", directory)
    run("patch", "--fuzz=0", directory, HERE / "window.patch")
    (proof / "Acceptance.lean").write_text(
        extract_comparison(before, source.read_text())
    )
    for name in ("Backing", "TailRead", "Probe"):
        shutil.copyfile(HERE / (name + ".lean"), proof / (name + ".lean"))
    libs = [
        proof,
        editor / "proofs/.lake/build/lib/lean",
        editor / ".lake/build/lib/lean",
        editor / "proofs/.lake/packages/batteries/.lake/build/lib/lean",
    ]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    for name in ("WheelDirectory", "Backing", "TailRead", "Acceptance", "Probe"):
        run(
            "lean",
            "-DwarningAsError=true",
            "-o",
            name + ".olean",
            name + ".lean",
            cwd=proof,
            env=env,
        )
    for name in ("TailRead", "Acceptance"):
        run("leanchecker", "--fresh", name, cwd=proof, env=env)
    import packages, forecast

    os.chdir(w)
    packages.compare(w)
    forecast.check()
    run(
        "lean",
        "--run",
        "Probe.lean",
        *(w / n for n in ("plain56", "mixed56", "page4k56")),
        cwd=proof,
        env=env,
    )
    print("matched native and maintained resolution-note suite", digest(binary))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-readable-tail-") as tmp:
        replay(Path(tmp))
