"""Check the release's public insertion implication and read both actual numeric projections."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "package-binding"))
import compare

native = runpy.run_path(str(here.parent / "construction/replay.py"))


def check(work, tool):
    receipt = json.loads((here.parent / "construction/receipt.json").read_text())
    assert native["digest"](tool) == receipt["candidate"]["sha256"]
    env, _ = compare.compile_reader(work)
    for module in [here / "Retained.lean", here.parent / "finalizers/Finalizers.lean"]:
        shutil.copy(module, work)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", module.stem+".olean", module.name],
                       cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", "--fresh", module.stem], cwd=work, env=env, check=True)
    fixtures = work / "fixture"
    fixtures.mkdir()
    native["h"]["sources"](fixtures)
    src, out = fixtures / "vexe-lld", fixtures / "edited"
    subprocess.run([tool, "--set-rpath", native["path"], "--output", out, src], check=True)
    pair = subprocess.check_output(["lean", "--run", "Retained.lean", src, out],
                                  cwd=work, env=env, text=True).strip()
    obs = receipt["observations"]
    assert [native["digest"](src),native["digest"](out)] == [obs["sha256"],obs["edited_sha256"]]
    assert pair == " -> ".join(map(str, obs["verdef"])), pair
    for exe, diagnostic in [(native["ROOT"]/"editor/.lake/build/bin/patchelf","no suitable startup DYNAMIC mapping"),
                            (tool,"no preceding same-page space for the three observations")]:
        out.write_bytes(b"sentinel")
        refused = subprocess.run([exe,"--set-rpath","/lib/"+"r"*3000,"--output",out,src],capture_output=True)
        assert refused.returncode == 1 and refused.stderr.strip() == ("patchelf: "+diagnostic).encode()
        assert out.read_bytes() == b"sentinel"
    print(pair)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-insertion-law-") as tmp:
        work = Path(tmp)
        tool = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else native["build"](work)
        check(work, tool)
