"""Verify the eight extra modules over the bound 1707 source-publication environment."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
public = here.parent.parent
domain = public.parents[2]
expected = json.loads((public / "joined/whole-admission.json").read_text())["additional_imported_modules"]
sources = (domain / "forced-stage/factoring/domain/TraceResources.lean",
           public.parents[1] / "shared-resident/GeometryInclusion.lean",
           public / "joined/GrowthAdmission.lean", public / "named-admission/NamedOriginal.lean",
           public / "named-admission/NamedAdmission.lean", here.parent / "NumericAdmission.lean",
           here.parent / "ObjectAdmission.lean", here / "PublicCarry.lean")
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
previous = json.loads(gzip.decompress((public / "joined/receipt.json.gz").read_bytes()))
search = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
bindings = dict(previous["ordinary_interfaces"])
for group in ["compiled_registered_sources", "extra_modules"]:
    bindings.update({name + ".olean": entry[1] for name, entry in previous[group].items()})
for name, bound in bindings.items():
    imported = next(root / name for root in search if (root / name).is_file())
    assert digest(imported) == bound, imported
with tempfile.TemporaryDirectory(prefix="wheel-admission-") as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
    def run(*args):
        return subprocess.run(args, env=env, cwd=work, check=True)
    for src in sources:
        binding = expected[src.stem]
        assert digest(src) == binding["source_sha256"], src
        shutil.copyfile(src, work / src.name)
        out = src.stem + ".olean"
        run("lean", "-DwarningAsError=true", "-o", out, src.name)
        assert digest(work / out) == binding["olean_sha256"], out
    run("leanchecker", "--fresh", "PublicCarry")
    if len(sys.argv) > 1:
        native, *captures = [Path(p).resolve() for p in sys.argv[1:]]
        assert captures and digest(native) == previous["native"]
        for capture in captures:
            assert any(all(digest(capture / tag / name) == fingerprint
                           for tag, files in family.items() for name, fingerprint in files.items())
                       for family in previous["fixtures"].values()), capture
            env.update(GROWTH_CASES=str(capture), RESIDENT_RESULT=str(work / "predicted.so"))
            run("lean", str(public / "PublicProbe.lean"))
            run("lean", str(here / "ResidentControl.lean"))
            data = capture / "default-fresh"
            assert (data / "original.so").is_file()
            shutil.copyfile(data / "original.so", work / "engine.so")
            run(native, "--replace-needed", "librelocanswer.so.1", "relocanswer.so.1",
                "--force-rpath", "--set-rpath", (data / "path").read_text(), "engine.so")
            assert (work / "engine.so").read_bytes() == (work / "predicted.so").read_bytes()
            print(f"resident compound publication SHA256 {digest(work / 'engine.so')}", flush=True)
