"""Verify the elected fixed file windows through the public fitted SET on original fixtures."""
import argparse
import gzip
import hashlib
import json
import os
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "imports", "editor", "work"):
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
sdk, imports, editor, work = (v.resolve() for v in (args.sdk, args.imports, args.editor, args.work))
work.mkdir(parents=True, exist_ok=False)
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()
env = dict(os.environ, PATH=str(sdk/"bin") + os.pathsep + os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str, [work, imports])))
def run(*argv, cwd=work):
    return subprocess.check_output(argv, cwd=cwd, env=env, text=True).strip()
result = {"compiler": digest(sdk/"bin/lean"), "editor": digest(editor),
          "modePublication": digest(imports/"ModePublication.olean"), "build": {}, "cases": []}
for name in ("FixedRead", "WindowCase"):
    src = here/(name+".lean")
    obj = work/(name+".olean")
    result["build"][name] = {"source": digest(src), "direct":
        {Path(s).name: digest(Path(s)) for s in run("lean", "--deps", src).splitlines()},
        "axioms": run("lean", "-DwarningAsError=true", "-o", obj, src.name, cwd=here)}
    result["build"][name]["olean"] = digest(obj)
run("leanchecker", "WindowCase")
fixture = here.parents[1]/"path-version-needs/fitting-source-choice/mode-source/public/shared-modes/fixture-bytes.json.gz"
result["fixtures"] = digest(fixture)
with gzip.open(fixture) as stream:
    fixtures = json.load(stream)
for mode in ("ordinary", "forced"):
    src, dest = work/(mode+"-5-moved.so"), work/(mode+"-native.so")
    src.write_bytes(bytes.fromhex(fixtures[src.name]))
    original = digest(src)
    request = "$ORIGIN/alternate"
    run(editor, *(["--force-rpath"] if mode == "forced" else []), "--set-rpath", request,
        "--output", dest, src)
    log = run("lean", "--run", here/"WindowCase.lean", src, request, mode, dest)
    assert digest(src) == original
    result["cases"].append({"mode": mode, "source": original, "output": digest(dest),
                            "request": request, "results": log.splitlines()})
(work/"receipt.json").write_text(json.dumps(result, indent=2)+"\n")
