"""Cold standalone build and original-file, process, ablation and kernel checks."""
import argparse
import io
import json
from pathlib import Path
import runpy
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from check import HERE, run as compare, sha
from fixtures import generate
from ablate import compare as ablate

parent = runpy.run_path(str(HERE.parent / "replay.py"))


def linux_tails(work, final):
    probes = HERE.parent / "initial-memory"
    sdk = parent["suite"]["SDK"] / "lean"
    work.mkdir()
    cases = runpy.run_path(str(probes/"replay.py"))["replay"](sdk, work)
    env = parent["suite"]["ENV"] | {"LEAN_PATH":str(final/"editor/.lake/build/lib/lean")}
    comparisons = []
    for v in cases["comparisons"]:
        result = subprocess.check_output([sdk, "--run", probes/"Read.lean", work/v["source"], work/v["compared"]],
            cwd=final/"editor", env=env, text=True).strip()
        assert result in ("true","false") and (result=="true") == v["same_exit"], (v, result)
        comparisons.append(v | dict(corrected_initial=result=="true"))
    return comparisons


def build(work, change):
    work.mkdir()
    cmd = ["git", "-C", parent["ROOT"], "archive", parent["BASE"], "editor"]
    with tarfile.open(fileobj=io.BytesIO(subprocess.check_output(cmd))) as archive:
        archive.extractall(work, filter="data")
    if change:
        subprocess.run(["git", "apply", HERE / change], cwd=work, check=True)
    editor = work / "editor"
    call = parent["call"]
    local = parent["ROOT"] / "editor/proofs/.lake/packages/batteries"
    dependency = editor / "proofs/.lake/packages/batteries"
    if local.exists():
        dependency.parent.mkdir(parents=True)
        call("git", "clone", "--quiet", "--local", "--no-checkout", local, dependency, cwd=work)
        call("git", "checkout", "--quiet", "4af7237d146261353907b06a01b6f3fc06cfa067", cwd=dependency)
        call("git", "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries", cwd=dependency)
    call("lake", "build", "patchelf", cwd=editor)
    call("sh", "proofs/check", cwd=editor)
    return editor / ".lake/build/bin/patchelf"


def replay(work, existing=None):
    if existing:
        baseline, intermediate, final = existing
        source, before, after = (d/"editor/.lake/build/bin/patchelf" for d in existing)
    else:
        baseline, intermediate, final = (work / n for n in ("baseline", "intermediate", "final"))
        source = build(baseline, None)
        before = build(intermediate, "candidate.patch")
        after = build(final, "mapped-values.patch")
    expected = json.loads((HERE / "subject.json").read_text())
    for name, exe in [("tag", source), ("intermediate", before), ("candidate", after)]:
        assert sha(exe) == expected["subjects"][name]["native"], name
    original = work / "originals"
    generate(original, source)
    public = work / "public"
    public.mkdir()
    primary = compare(baseline, final, original, public)
    neighbors = work / "neighbors"
    neighbors.mkdir()
    cases = ablate(intermediate, final, neighbors)
    tails = subprocess.check_output(["lake", "env", "lean", HERE/"Tails.lean"], cwd=final/"editor",
        env=parent["suite"]["ENV"], text=True).splitlines()
    return dict(public=primary, ablation=cases, tails=tails, linux_tails=linux_tails(work/"tails", final))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--existing", nargs=3, type=lambda p: Path(p).resolve(),
                        metavar=("TAG", "FIRST_GUARD", "FINAL"))
    with TemporaryDirectory(prefix="patchelf-observed-writes-") as tmp:
        print(json.dumps(replay(Path(tmp), parser.parse_args().existing), indent=2))
