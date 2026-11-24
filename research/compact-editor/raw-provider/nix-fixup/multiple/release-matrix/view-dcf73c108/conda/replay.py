"""Exercise the same default Conda relocation on the original and scheduled ELF readers."""
import gzip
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
previous = here.parent.parent / "assignment-e19d4a52d/conda"
old = runpy.run_path(str(previous / "replay.py"))
driver, digest, repo = old["driver"], old["digest"], old["repo"]
commit = "dcf73c108dd5898487b04e2fc040123352aae904"
candidate_sha = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"


def main(candidate, prior, output):
    prior_run = json.loads(gzip.decompress((previous/"result.json.gz").read_bytes()))
    assert digest(previous/"replay.py") == prior_run["runner_sha256"]
    assert digest(old["shared"]["PREVIOUS"]/"build.sh") == prior_run["recipe_sha256"]
    assert digest(driver["BUILDER"]) == prior_run["builder_sha256"]
    assert digest(prior) == prior_run["subjects"]["candidate"]["editor_sha256"] and digest(candidate) == candidate_sha
    versions = {n:importlib.metadata.version(n) for n in prior_run["versions"]}
    installed = Path(inspect.getfile(driver["api"])).parent.parent
    modules = {f:digest(installed/f) for f in prior_run["conda_build_source"]}
    installer = Path(shutil.which("micromamba")).resolve()
    assert versions == prior_run["versions"] and modules == prior_run["conda_build_source"]
    assert digest(installer) == prior_run["micromamba"]["sha256"]
    ref = prior_run["subjects"]["reference"]
    profiles = {}
    with TemporaryDirectory(prefix="conda-view-") as stage:
        work = Path(stage)
        for name, expected in ref["sources"].items():
            path = work/name
            path.write_bytes(subprocess.check_output(["git","-C",repo,"show",f"{ref['commit']}:src/{name}"]))
            assert digest(path) == expected
        subprocess.run(ref["compile"],cwd=work,check=True)
        assert digest(work/"patchelf") == ref["editor_sha256"]
        for name, tool in (("candidate",candidate),("prior",prior),("reference",work/"patchelf")):
            prefix = work/"same-prefix"
            prefix.mkdir()
            profiles[name] = driver["one"](prefix,tool,installer)
            shutil.rmtree(prefix)
    current = profiles["candidate"]
    for profile in profiles.values():
        assert sorted(profile["calls"]) == sorted(current["calls"])
        assert all(profile[k] == current[k] for k in ("build_prefix","file_sha256","public","processes","paths"))
    c = {"commit":commit,"editor_sha256":candidate_sha,"sdk":prior_run["subjects"]["candidate"]["sdk"]}
    cp = prior_run["subjects"]["candidate"]
    sources = ("editor/Editor/AreaQuery.lean","editor/Editor/Header.lean","editor/Editor/Section.lean","editor/Editor/Dynamic.lean")
    lean = {role:{name:old["shared"]["repository_sha"](rev,name) for name in sources}
            for role,rev in (("candidate",commit),("prior",cp["commit"]))}
    result = {"subjects":{"candidate":c,"prior":cp,"reference":ref},"profiles":profiles,"reader_sources":lean,
              "versions":versions,"conda_build_source":modules,"micromamba":prior_run["micromamba"],"python":sys.version,
              "recipe_sha256":prior_run["recipe_sha256"],"builder_sha256":prior_run["builder_sha256"],
              "previous_receipt_sha256":digest(previous/"result.json.gz"),"runner_sha256":digest(Path(__file__)),
              "assertions":prior_run["assertions"]}
    output.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
