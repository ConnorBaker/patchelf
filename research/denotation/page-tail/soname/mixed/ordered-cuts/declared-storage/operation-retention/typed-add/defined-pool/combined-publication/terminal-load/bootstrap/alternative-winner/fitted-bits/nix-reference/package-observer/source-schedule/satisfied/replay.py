"""Replay an ordinary SET twice on the four registered installed-libz packages."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SCHEDULE = HERE.parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_inputs(sdk, tiers):
    build = json.loads((SCHEDULE / "verified.json").read_text())["build"]
    assert digest(sdk / "lean") == build["sdk"]
    boot = next(p for p in HERE.parents if p.name == "bootstrap")
    with gzip.open(boot / "bindings.json.gz") as stream:
        modules = json.load(stream)["modules"]
    with gzip.open(SCHEDULE.parents[2] / "ordinary-source/parent-vm.json.gz") as stream:
        parent = json.load(stream)["facets"]
    rows = {n: (r["direct"], parent[n]) for n, r in modules.items()}
    with gzip.open(SCHEDULE / "returned-file/verified.json.gz") as stream:
        returned = json.load(stream)["details"]
    for group in [build["recompiled"], json.loads((SCHEDULE / "reader.json").read_text())["new"], returned]:
        for n, r in group.items():
            rows[n] = r["direct"], r.get("facets") or {".olean": r["olean"]}
    seen = set()
    pending = ["Returned"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        deps, facets = rows[name]
        for ext, expected in facets.items():
            relative = name.replace(".", "/") + ext
            actual = next(d / relative for d in tiers if (d / relative).is_file())
            assert digest(actual) == expected, (name, ext)
        seen.add(name)
        pending.extend(deps)
    return len(seen)


def replay(sdk, tiers, workspace):
    count = verify_inputs(sdk, tiers)
    env = dict(os.environ, PATH=os.pathsep.join([str(sdk), os.environ["PATH"]]),
               LEAN_PATH=os.pathsep.join(map(str, [workspace, *tiers])))
    def run(args, **kwargs):
        return subprocess.run(args, cwd=workspace, env=env, text=True, capture_output=True, **kwargs)
    shutil.copyfile(HERE / "Satisfied.lean", workspace / "Satisfied.lean")
    kernel = run([sdk / "lean", "-DwarningAsError=true", "-o", "Satisfied.olean", "Satisfied.lean"], check=True)
    assert "sorryAx" not in kernel.stdout
    run([sdk / "leanchecker", "--fresh", "Satisfied"], check=True)
    record = json.loads((SCHEDULE.parent / "installed-provider.json").read_text())
    outputs = record["results"]
    original = outputs["original"]["native"]["runpath"]
    key = original.split("/nix/store/")[1].split("-")[0]
    rows = {}
    for label, info in outputs.items():
        source = Path(info["registered"]) / "libz.so.1"
        assert digest(source) == info["sha256"]
        dest = workspace / (label + ".out")
        prior = b"prior"
        dest.write_bytes(prior)
        trial = run([sdk / "lean", "--run", HERE / "SatisfactionReplay.lean", source, dest,
                     str(record["originalHashAddress"]), key])
        fixed = label != "original"
        accepted = label != "default"
        same_context = label in ("upstream", "fallback")
        tf = lambda value: str(value).lower()
        assert trial.stdout.strip() == (f"sourceFixed={tf(fixed)} exactNoWarning={tf(fixed)} "
                                        f"contextAgrees={tf(same_context)}"), (label, trial.stdout)
        assert trial.returncode == (0 if accepted else 1)
        assert trial.stderr.strip() == ("" if accepted else "patchelf: published file contains the registered hash")
        wanted = outputs["fallback"]["sha256"] if label == "original" else info["sha256"]
        assert digest(dest) == wanted if accepted else dest.read_bytes() == prior
        rows[label] = {"source": digest(source), "exit": trial.returncode, "observations": trial.stdout.strip(),
                       "error": trial.stderr.strip(), "destinationSHA256": digest(dest),
                       "identical": dest.read_bytes() == source.read_bytes(), "priorIntact": dest.read_bytes() == prior}
    return {"originalImports": count, "axioms": kernel.stdout.strip().splitlines(), "controls": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk", type=Path)
    parser.add_argument("tiers", nargs="+", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        record = replay(args.sdk.resolve(), [p.resolve() for p in args.tiers], Path(work))
    print(json.dumps(record, indent=2, sort_keys=True))
