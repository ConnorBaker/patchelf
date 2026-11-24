"""Run the existing offline versioned recipe on identical inputs with three editors."""
import gzip
import hashlib
import importlib.metadata
import inspect
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PREVIOUS = ROOT.parent.parent / "resolver-5738d9a6" / "conda"
DRIVER = runpy.run_path(str(PREVIOUS / "replay.py"))
repo = DRIVER["REPO"]
digest = DRIVER["digest"]
source = "ae6211e8284d19e81bcae6da2c3ed45bfc964352"
upstream = "2b4b49d36b62690860414dd127f567be4f1f3208"


def repository_sha(revision, filename):
    raw = subprocess.check_output(["git","-C",repo,"show",f"{revision}:{filename}"])
    return hashlib.sha256(raw).hexdigest()


def main():
    candidate, prior, reference, output = (Path(arg).resolve() for arg in sys.argv[1:])
    with gzip.open(PREVIOUS / "result.json.gz", "rt") as f:
        historical = json.load(f)
    assert digest(PREVIOUS / "replay.py") == historical["runner_sha256"]
    assert digest(reference) == "8ae57fc4e893542eb4610213a53dd5c668075fd520fec8d78013798e1b97de86"
    assert digest(prior) == historical["profiles"]["candidate"]["native_sha256"]
    assert digest(candidate) == "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b"
    assert historical["upstream_cpp_and_tests"] == upstream
    versions = {name: importlib.metadata.version(name) for name in historical["versions"]}
    assert versions == historical["versions"]
    installer = Path(shutil.which("micromamba")).resolve()
    assert digest(installer) == historical["micromamba"]["sha256"]
    installed = Path(inspect.getfile(DRIVER["api"])).parent.parent
    modules = {item:digest(installed / item) for item in historical["conda_build_source"]}
    assert modules == historical["conda_build_source"]
    assert digest(DRIVER["BUILDER"]) == historical["builder_sha256"]
    assert digest(PREVIOUS / "build.sh") == historical["recipe_sha256"]
    profiles = {}
    with TemporaryDirectory(prefix="conda-patchelf-name-") as temp:
        work = Path(temp) / "same-prefix"
        for role, native in (("candidate",candidate),("prior",prior),("reference",reference)):
            work.mkdir()
            profiles[role] = DRIVER["one"](work,native,installer)
            shutil.rmtree(work)
    new = profiles["candidate"]
    for row in profiles.values():
        assert row["build_prefix"] == new["build_prefix"]
        assert sorted(row["calls"]) == sorted(new["calls"])
        assert all(row[k] == new[k] for k in ("file_sha256","public","processes","paths"))
    cpp = {name:repository_sha(upstream,"src/"+name) for name in ("patchelf.cc","patchelf.h","elf.h")}
    assert cpp == historical["reference_source"]
    revisions = {"candidate":source,"prior":historical["source_commit"],"reference":upstream}
    lean_sources = {role:{item:repository_sha(rev,item) for item in ("editor/Main.lean","editor/Editor/Dynamic.lean","editor/Editor/output.cpp","editor/lean-toolchain")}
                    for role,rev in revisions.items() if role != "reference"}
    result = {"revisions":revisions,"production_source_sha256":lean_sources,"reference_source":cpp,
              "reference_compile":["c++","-std=c++17","-O0","-D_FILE_OFFSET_BITS=64","<private absolute path>/patchelf.cc","-o","<private>/patchelf"],
              "python":sys.version,"versions":versions,"conda_build_source":modules,
              "micromamba":historical["micromamba"],"builder_sha256":digest(DRIVER["BUILDER"]),
              "recipe_sha256":digest(PREVIOUS/"build.sh"),"historical_one_driver_sha256":digest(PREVIOUS/"replay.py"),
              "runner_sha256":digest(Path(__file__)),"previous_receipt_sha256":digest(PREVIOUS/"result.json.gz"),
              "all_three_same_build_prefix":True,"matched_editor_input_and_output_sha256":True,"profiles":profiles}
    output.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))


if __name__ == "__main__":
    main()
