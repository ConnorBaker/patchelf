"""Run 48 ordinary Automake scripts, then the version-definition case with LLD."""
import io
import json
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[5]
EXTRA = ROOT / "research/compact-editor/active-table-source/lld-first/occurrence-suite-extra/replay.py"
prior = runpy.run_path(str(EXTRA))
UPSTREAM, DRIVER = prior["UPSTREAM"], prior["DRIVER"]
FIXED = prior["VERDEF"]["FIXED"]
SELECTED = ROOT / "editor/.lake/build/bin/patchelf"
names = DRIVER.with_name("ordinary-scripts.txt")
digest = prior["VERDEF"]["digest"]


def prepare(work):
    stock = work / "stock"
    with tarfile.open(fileobj=io.BytesIO(prior["git"]("archive", UPSTREAM))) as archive:
        archive.extractall(stock, filter="data")
    fixtures = work / "fixtures.mk"
    fixtures.write_text("originals: $(check_PROGRAMS) $(check_DATA) $(check_SCRIPTS)\n")
    jobs = (["./bootstrap.sh"], ["./configure", "CXXFLAGS=-g -O2 -ffile-prefix-map="+str(stock)+"=."],
            ["make", "-j4"], ["make", "-j4", "-C", "tests", "-f", "Makefile", "-f", fixtures, "originals"])
    for argv in jobs:
        result = sp.run(argv, cwd=stock, env=FIXED, stdout=sp.PIPE, stderr=sp.STDOUT)
        if result.returncode:
            raise RuntimeError(result.stdout[-3000:].decode())
    shutil.copyfile(stock/"src/patchelf", work/"reference")
    (work/"reference").chmod(0o755)
    (work/"qa").mkdir()
    sp.run(["tar", "cf", work/"qa/pristine.tar", "tests"], cwd=stock, check=True)
    stock.rename(work/"configured")


def compare(work, candidate):
    ref = work / "reference"
    bins = {"reference":ref, "previous":SELECTED, "candidate":candidate}
    assert digest(SELECTED) == "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
    assert digest(ref) == "4f3087ecf29ec684530d1f8a20f9393717c8123e36c362e839422dc794618023"
    args = [sys.executable, "-B", DRIVER, work, ROOT, "fixed", candidate, SELECTED, ref]
    sp.run(args, env=FIXED, check=True, stdout=sys.stderr)
    roles = {}
    script = work/"configured/tests/verdef-relocate.sh"
    env = FIXED | {"PATH":FIXED["PATH"]+":"+str(prior["VERDEF"]["LLD"])}
    for role, exe in bins.items():
        row = json.loads((work/f"ordinary-fixed-{role}.json").read_text())
        native = digest(exe)
        assert row["native"] == native and set(row["tests"]) == set(names.read_text().splitlines())
        assert row["totals"]["TOTAL"] == 48 and row["restored_source_blobs"] == 105
        directory = work / ("lld-" + role)
        directory.mkdir()
        run = sp.run([script], cwd=directory, env=env | {"PATCHELF":str(exe),"PATCHELF_DEBUG":"1"},
                     capture_output=True, text=True)
        output = directory/"scratch/verdef-relocate/vexe-lld"
        assert output.is_file(), (role,run.returncode,run.stdout,run.stderr[-1000:])
        observed = sp.check_output([output], cwd=directory, env=env)
        assert observed == b"42"
        roles[role] = {"native":native, "make_exit":row["make_exit"], "totals":row["totals"],
                       "other_verdicts":{k:v for k,v in row["tests"].items() if v != "PASS"},
                       "lld":{"script_status":run.returncode,"stdout_lines":run.stdout.splitlines(),
                              "error_lines":[l for l in run.stderr.splitlines() if l.startswith("patchelf:")],
                              "elf_sha256":digest(output),"program_stdout":observed.decode()}}
    return {"upstream":UPSTREAM,"seed":2085591,"property_iterations":25,"ordinary_driver_sha256":digest(DRIVER),
            "ordinary_inventory_sha256":digest(names),"restored_source_blobs_per_ordinary_run":105,
            "lld_script_sha256":digest(script),"lld":str(prior["VERDEF"]["LLD"]),"roles":roles}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-suite-") as tmp:
        work = Path(tmp)
        prepare(work)
        print(json.dumps(compare(work, Path(sys.argv[1]).resolve()), indent=2))
