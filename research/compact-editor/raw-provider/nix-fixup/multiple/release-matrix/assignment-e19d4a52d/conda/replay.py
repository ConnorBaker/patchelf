"""Compare one versioned Conda recipe using two release-bound Lean editors and pinned C++."""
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

here = Path(__file__).resolve().parent
matrix = here.parent.parent
previous = matrix / "name-ae6211e82/conda"
shared = runpy.run_path(str(previous / "replay.py"))
driver = shared["DRIVER"]
digest, repo = driver["digest"], driver["REPO"]


def main(candidate, prior, output):
    with gzip.open(previous / "result.json.gz", "rt") as f:
        prior_run = json.load(f)
    assert digest(previous/"replay.py") == prior_run["runner_sha256"]
    assert digest(shared["PREVIOUS"]/"replay.py") == prior_run["historical_one_driver_sha256"]
    assert digest(driver["BUILDER"]) == prior_run["builder_sha256"]
    assert digest(shared["PREVIOUS"]/"build.sh") == prior_run["recipe_sha256"]
    versions = {key:importlib.metadata.version(key) for key in prior_run["versions"]}
    library = Path(inspect.getfile(driver["api"])).parent.parent
    modules = {p:digest(library/p) for p in prior_run["conda_build_source"]}
    assert versions == prior_run["versions"] and modules == prior_run["conda_build_source"]
    installer = Path(shutil.which("micromamba")).resolve()
    assert digest(installer) == prior_run["micromamba"]["sha256"]
    tools = {"candidate":candidate, "prior":prior}
    subjects = {}
    for label, name in (("candidate","direct-name-assignment.json"),("prior","direct-ordered-windows.json")):
        release = repo/"research/compact-editor/resolution-note/repeat"/name
        pin = json.loads(release.read_text())
        assert digest(tools[label]) == pin["editor_sha256"]
        subjects[label] = {key:pin[key] for key in ("commit","distribution","sdk","editor_sha256")}
        subjects[label]["receipt_sha256"] = digest(release)
        subjects[label]["dynamic_lean_sha256"] = shared["repository_sha"](pin["commit"],"editor/Editor/Dynamic.lean")
    profiles = {}
    with TemporaryDirectory(prefix="conda-assignment-") as temp:
        work = Path(temp)
        cpp = work/"cpp"
        cpp.mkdir()
        upstream = prior_run["revisions"]["reference"]
        for name, expect in prior_run["reference_source"].items():
            source = cpp/name
            source.write_bytes(subprocess.check_output(["git","-C",repo,"show",f"{upstream}:src/{name}"]))
            assert digest(source) == expect
        command = ["c++","-std=c++17","-O0","-D_FILE_OFFSET_BITS=64","patchelf.cc","-o","patchelf"]
        subprocess.run(command,cwd=cpp,check=True)
        tools["reference"] = cpp/"patchelf"
        subjects["reference"] = {"commit":upstream,"compile":command,"sources":prior_run["reference_source"],
                                 "editor_sha256":digest(tools["reference"])}
        prefix = work/"same-prefix"
        for label, tool in tools.items():
            prefix.mkdir()
            profiles[label] = driver["one"](prefix,tool,installer)
            shutil.rmtree(prefix)
    new = profiles["candidate"]
    for row in profiles.values():
        assert sorted(row["calls"]) == sorted(new["calls"])
        assert all(row[k] == new[k] for k in ("build_prefix","file_sha256","public","processes","paths"))
    result = {"subjects":subjects,"profiles":profiles,"versions":versions,"python":sys.version,
              "conda_build_source":modules,"micromamba":prior_run["micromamba"],
              "recipe_sha256":prior_run["recipe_sha256"],"builder_sha256":prior_run["builder_sha256"],
              "previous_run_sha256":digest(previous/"result.json.gz"),"runner_sha256":digest(Path(__file__)),
              "assertions":["four traced native calls per build, identical original/final ELF digests",
                            "same two installed members and GNU version requirement at the same build prefix",
                            "real installed, moved, withdrawn, restored, reinstalled loader observations"]}
    output.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
