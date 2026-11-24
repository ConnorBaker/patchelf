"""Compare the original four package groups on a common path, then run their current entry."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
api = runpy.run_path(str(HERE/"replay.py"))
ROOT, MATRIX, CANDIDATE, git = (api[k] for k in ("ROOT","MATRIX","CANDIDATE","git"))
digest, load, store = (api["COLLECT"][k] for k in ("digest","load","store"))
BASE = "dcf73c108dd5898487b04e2fc040123352aae904"
CURRENT = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"

def prepare(w, baseline):
    pin = baseline["tools"]
    compiler = load(MATRIX/"tail-1621f48b8/maintained.json.gz")
    text = git("show",BASE+":editor/README.md").decode()
    source = text.split("<<'CPP'\n")[-1].split("\nCPP")[0]+'\n'
    (w/"scan.cc").write_text(source)
    assert digest(w/"scan.cc") == compiler["scanner_source"] == baseline["scanner_source"]
    flags = shlex.split(compiler["scanner_compile"])
    flags[2], flags[-1] = str(w/"scan.cc"), str(w/"scanner")
    subprocess.run(flags,check=True)
    assert digest(w/"scanner") == pin["scanner"]
    cpp = w/"cpp/upstream/patchelf"
    cpp.parent.mkdir(parents=True)
    for name, expected in baseline["reference_source_blobs"].items():
        path = cpp.parent/name
        path.write_bytes(git("show",baseline["reference_commit"]+":src/"+name))
        assert digest(path) == expected
    subprocess.run(["c++","-std=c++17","-O0","-D_FILE_OFFSET_BITS=64",cpp.parent/"patchelf.cc","-o",cpp],check=True)
    hook = load(ROOT/baseline["audit_hook_source"])[baseline["audit_hook_key"]]
    (w/"sitecustomize.py").write_text(hook)
    assert digest(w/"sitecustomize.py") == baseline["audit_hook_sha256"]
    return cpp

def exercise(w, tool, label, commit, baseline, cpp):
    revision = CURRENT if label=="current" else BASE
    tests = w/label/"editor/tests"
    tests.mkdir(parents=True)
    names = git("ls-tree","-r","--name-only",revision+":editor/tests").decode().splitlines()
    for name in names:
        (tests/name).write_bytes(git("show",revision+":editor/tests/"+name))
    original = ROOT/baseline["driver"]
    assert digest(original)==baseline["driver_sha256"]
    driver = w/"groups.py"
    script = original.read_text()
    if label=="current":
        args = "c.OLD, c.NEW)"
        assert "readelf, OLD, NEW, dynamic=dynamic)" in (tests/"comparison.py").read_text()
        assert script.count(args)==1
        script = script.replace(args, "c.OLD, c.NEW, dynamic=c.dynamic)")
    driver.write_text(script)
    binary = w/"subject"
    shutil.copy2(tool,binary)
    package = w/"package"
    env = os.environ|{"PYTHONPATH":str(w),"PYTHONDONTWRITEBYTECODE":"1","TEST_CANDIDATE":str(binary),
                      "TEST_SCANNER":str(w/"scanner"),"TEST_CALLS":str(w/(label+"-calls"))}
    p = subprocess.run([sys.executable,"-B",driver,tests,binary,cpp,w/"scanner",package],cwd=ROOT,env=env,capture_output=True)
    assert p.returncode==0, p.stderr.decode()
    shutil.rmtree(package)
    log, = w.glob(label+"-calls.*")
    calls = json.loads(log.read_text())
    counts = dict(Counter(x["role"] for x in calls))
    assert label=="current" or counts==baseline["counts"]
    return calls, {"source":commit,"test_source":revision,"test_tree":git("rev-parse",revision+":editor/tests").decode().strip(),
                   "tool":digest(binary),"driver":digest(driver),"status":p.returncode,"counts":counts,"total":len(calls)}

def replay(w, previous, candidate, out):
    original=MATRIX/"view-dcf73c108/maintained.json.gz"
    assert digest(original)=="977ecc07ed7855ac8136bc43a2b048c7df9ef06c456568f8dfb393cbefd33eb4"
    baseline=load(original)
    assert digest(previous)==baseline["tools"]["editor"] and digest(candidate)==CANDIDATE
    cpp=prepare(w,baseline)
    calls, profiles={},{}
    for label,tool,source in (("previous",previous,BASE),("candidate",candidate,CURRENT),("current",candidate,CURRENT)):
        calls[label],profiles[label]=exercise(w,tool,label,source,baseline,cpp)
    assert calls["previous"]==calls["candidate"]
    out.mkdir(exist_ok=True,parents=True)
    store(out/"maintained-calls.json.gz",calls)
    store(out/"maintained.json.gz",{"upstream":baseline["reference_commit"],"cpp":digest(cpp),"scanner":digest(w/"scanner"),
        "baseline_sha256":digest(original),"recording_hook":baseline["audit_hook_sha256"],"groups":baseline["groups"],
        "profiles":profiles,"calls_sha256":digest(out/"maintained-calls.json.gz"),"same_historical_calls":len(calls["previous"])})

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("previous","candidate","destination"):
        p.add_argument(name,type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-occurrence-packages-") as tmp:
        replay(Path(tmp),a.previous.resolve(),a.candidate.resolve(),a.destination.resolve())
