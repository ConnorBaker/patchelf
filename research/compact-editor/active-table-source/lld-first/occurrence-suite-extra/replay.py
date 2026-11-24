"""Run the 15 fixed-PATH cases outside the ordinary 48, then run verdef with LLD."""
import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
MATRIX = ROOT / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix"
DRIVER = MATRIX / "extent-fd0e939c8/ordinary.py"
VERDEF = runpy.run_path(str(HERE.parent.parent / "version-package/replay.py"))
COLLECT = runpy.run_path(str(MATRIX / "assignment-e19d4a52d/collect.py"))
digest, store = COLLECT["digest"], COLLECT["store"]
UPSTREAM = VERDEF["UPSTREAM"]
PREVIOUS = runpy.run_path(str(HERE.parents[1]/"lld-startup/historical.py"))["BASELINE"]
CANDIDATE = "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
PLAN = "ad54bbbe1c35be9867a3e589302e2c02afc3aff7"

def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])

def inventory():
    release = json.loads(git("show", PLAN + ":editor/tests/upstream-suite.json"))
    fixed = {name: verdict for name, _, verdict, _ in release["cases"] if verdict != "UNVERIFIED"}
    ordinary = set(DRIVER.with_name("ordinary-scripts.txt").read_text().splitlines())
    assert len(fixed) == 63 and len(ordinary) == 48 and ordinary <= fixed.keys()
    return {name: fixed[name] for name in sorted(fixed.keys() - ordinary)}

def fixed(w, binary):
    stock = w / "stock"
    with tarfile.open(fileobj=io.BytesIO(git("archive", UPSTREAM))) as archive:
        archive.extractall(stock, filter="data")
    (w/"fixtures.mk").write_text("originals: $(check_PROGRAMS) $(check_DATA) $(check_SCRIPTS)\n")
    for args in (["./bootstrap.sh"], ["./configure", "CXXFLAGS=-g -O2 -ffile-prefix-map="+str(stock)+"=."],
                 ["make","-j4"], ["make","-j4","-C","tests","-f","Makefile","-f",w/"fixtures.mk","originals"]):
        subprocess.run(args, cwd=stock, env=VERDEF["FIXED"], check=True, stdout=subprocess.DEVNULL)
    shutil.copy(stock/"src/patchelf",w/"reference")
    (w/"qa").mkdir()
    subprocess.run(["tar","cf",w/"qa/pristine.tar","tests"],cwd=stock,check=True)
    stock.rename(w/"configured")
    runner = w/"runner"
    runner.mkdir()
    shutil.copy(DRIVER,runner/"ordinary.py")
    (runner/"ordinary-scripts.txt").write_text("\n".join(inventory())+"\n")
    subprocess.run([sys.executable,"-B",runner/"ordinary.py",w,ROOT,"extras",binary,
                    PREVIOUS,w/"reference"],check=True)

def lld(w, binary):
    stock = w/"stock"
    shutil.copytree(w/"configured",stock,symlinks=True)
    env = VERDEF["FIXED"] | {"PATH":VERDEF["FIXED"]["PATH"]+":"+str(VERDEF["LLD"])}
    reader = HERE.parent.parent/"version-package/version-reader.c"
    subprocess.run(["cc","-Wall","-Wextra","-Werror","-shared","-fPIC","-o","version-reader.so",reader,"-ldl"],
                   cwd=stock,env=env,check=True)
    return {role: VERDEF["report"](stock,exe,digest(exe),env,"lld-"+role)
            for role,exe in (("reference",w/"reference"),("previous",PREVIOUS),("candidate",binary))}

def collect(w, reports, dest):
    dest.mkdir(parents=True, exist_ok=True)
    names = inventory()
    assert (w/"runner/ordinary-scripts.txt").read_text().splitlines() == list(names)
    selected = json.loads((HERE.parent.parent/"version-package/receipt.json").read_text())
    assert selected["upstream"] == UPSTREAM and digest(w/"reference") == selected["cpp_sha256"]
    natives = {"candidate":CANDIDATE,"previous":selected["lean_sha256"],"reference":selected["cpp_sha256"]}
    expected = {"reference":"PASS", "previous":"FAIL", "candidate":"FAIL"}
    fixed_runs, logs = {}, {}
    for role, native in natives.items():
        stem = w/("ordinary-extras-"+role)
        ran = json.loads(stem.with_suffix(".json").read_text())
        raw = json.loads(gzip.decompress(stem.with_suffix(".raw.json.gz").read_bytes()))
        assert ran["tests"] == names and ran["native"] == native and ran["make_exit"] == 0
        assert ran["restored_source_blobs"] == 105 and ran["totals"]["TOTAL"] == len(names) == 15
        assert hashlib.sha256(base64.b64decode(raw["make.check.stdout"])).hexdigest() == ran["automake_stdout_sha256"]
        for name, verdict in names.items():
            assert (":test-result: "+verdict).encode() in base64.b64decode(raw[name+".trs"]).splitlines()
        assert ":test-result: "+expected[role] in reports[role]["trs"].splitlines()
        fixed_runs[role], logs[role] = ran, raw
    store(dest/"logs.json.gz",logs)
    files = COLLECT["manifest"](w/"qa/pristine.tar")
    store(dest/"fixtures.json.gz",files)
    release = COLLECT["load"](MATRIX/"view-dcf73c108/stock.json.gz")
    assert digest(DRIVER) == digest(w/"runner/ordinary.py") == release["runner"]["sha256"]
    tracked_patch = HERE.parent/"occurrences/occurrences.patch"
    assert digest(tracked_patch) == "f84ed10506f923ef29cfb7ef3c6cad822fa9495f801997d28965361d86f4d4c5"
    # The original unified diff kept a leading space on each blank context line.
    patch = w/"occurrences.patch"
    lines = tracked_patch.read_bytes().splitlines(keepends=True)
    patch.write_bytes(b"".join(b" \n" if line == b"\n" else line for line in lines))
    assert digest(patch) == "cdee5a4e51515c104375adafa3efd373dbad9b8de18b7c03e79d4deccbed73dd"
    source = w/"editor/Editor/Versions.lean"
    source.parent.mkdir(parents=True)
    source.write_bytes(git("show","392703b1941fe471ac03553830d08214620cf00a:editor/Editor/Versions.lean"))
    subprocess.run(["git","apply",patch],cwd=w,check=True)
    assert git("hash-object",source).decode().strip() == "036ff817b4e3c8f7ba2f39bb2e200a2bb299d090"
    store(dest/"receipt.json.gz",{"upstream":UPSTREAM,"ledger_revision":PLAN,"native":natives,
        "candidate_base":"392703b1941fe471ac03553830d08214620cf00a","version_patch":digest(patch),
        "version_source_blob":"036ff817b4e3c8f7ba2f39bb2e200a2bb299d090","fixed_environment":VERDEF["FIXED"],
        "runner":digest(DRIVER),"fixture_members":len(files),"fixture_manifest":digest(dest/"fixtures.json.gz"),
        "fixed_runs":fixed_runs,"logs_sha256":digest(dest/"logs.json.gz"),"lld_22":reports,
        "lld_binary_sha256":digest(VERDEF["LLD"]/"ld.lld")})

if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("binary",type=Path)
    args.add_argument("destination",type=Path)
    opts = args.parse_args()
    exe=opts.binary.resolve()
    assert digest(exe) == CANDIDATE
    assert digest(PREVIOUS) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    with tempfile.TemporaryDirectory(prefix="patchelf-occurrence-extra-") as tmp:
        work=Path(tmp)
        fixed(work,exe)
        collect(work,lld(work,exe),opts.destination.resolve())
