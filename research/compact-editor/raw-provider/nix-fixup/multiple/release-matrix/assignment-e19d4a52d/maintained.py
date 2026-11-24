"""Run both pinned test trees through the historical four-group driver and call recorder."""
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
previous, candidate, scanner, output = (Path(v).resolve() for v in sys.argv[1:])
root = next(p for p in here.parents if (p / "editor/Editor").is_dir())
prior = here.parent / "name-ae6211e82/maintained.json.gz"
def sha(data):
    return hashlib.sha256(data).hexdigest()
def save(name, value):
    path = output / name
    path.write_bytes(gzip.compress((json.dumps(value, sort_keys=True, indent=2) + "\n").encode(), mtime=0))
    return sha(path.read_bytes())
def git(*args):
    return subprocess.check_output(["git", "-C", root, *args])
assert sha(prior.read_bytes()) == "e760a47fc2003ce0dd00007556631298ad3eee1d66820956e313249ae20c66fb"
spec = json.loads(gzip.decompress(prior.read_bytes()))
driver = root / spec["driver"]
hook = json.loads(gzip.decompress((root / spec["audit_hook_source"]).read_bytes()))[spec["audit_hook_key"]]
assert sha(driver.read_bytes()) == spec["driver_sha256"] and sha(hook.encode()) == spec["audit_hook_sha256"]
assert sha(scanner.read_bytes()) == spec["tools"]["scanner"]
pins = [("previous", previous, "ae6211e8284d19e81bcae6da2c3ed45bfc964352", spec["tools"]["editor"]),
        ("candidate", candidate, "e19d4a52d6578db1f74769b39f1a588e74f22c8a", "37f2143c2b71129c28c8e50921b9bcf5c097dbc4bd416bae5e3acda31d527b3a")]
summary = {k: spec[k] for k in ("audit_hook_source", "audit_hook_key", "audit_hook_sha256", "driver",
           "driver_sha256", "reference_commit", "reference_source_blobs", "reference_compile", "groups",
           "scanner_source", "scope")}
summary["profiles"] = {}
output.mkdir(exist_ok=True, parents=True)
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    cppdir = work / "cpp/upstream"
    cppdir.mkdir(parents=True)
    cpp = cppdir / "patchelf"
    for name, expected in spec["reference_source_blobs"].items():
        source = git("show", spec["reference_commit"] + ":src/" + name)
        assert sha(source) == expected
        (cppdir / name).write_bytes(source)
    subprocess.run(["c++", "-std=c++17", "-O0", "-D_FILE_OFFSET_BITS=64", cppdir / "patchelf.cc", "-o", cpp], check=True)
    (work / "sitecustomize.py").write_text(hook)
    for label, tool, commit, expected in pins:
        assert sha(tool.read_bytes()) == expected
        tests = work / label / "editor/tests"
        tests.mkdir(parents=True)
        tree = git("rev-parse", commit + ":editor/tests").decode().strip()
        tracked = git("ls-tree", "-r", "--name-only", tree).decode().splitlines()
        hashes = {}
        for name in tracked:
            data = git("show", commit + ":editor/tests/" + name)
            (tests / name).parent.mkdir(parents=True, exist_ok=True)
            (tests / name).write_bytes(data)
            hashes[name] = sha(data)
        assert hashes == spec["all_test_files"]
        env = dict(os.environ, PYTHONPATH=str(work), PYTHONDONTWRITEBYTECODE="1", TEST_CANDIDATE=str(tool),
                   TEST_SCANNER=str(scanner), TEST_CALLS=str(work / (label + "-calls")))
        run = subprocess.run([sys.executable, "-B", driver, tests, tool, cpp, scanner, work / (label + "-package")],
                             cwd=root, capture_output=True, env=env)
        assert run.returncode == 0, run.stderr.decode()
        log, = work.glob(label + "-calls.*")
        calls = json.loads(log.read_text())
        role_counts = Counter(row["role"] for row in calls)
        assert role_counts == spec["counts"] and len(calls) == spec["all_subprocesses"]
        assert Counter(row["status"] for row in calls if row["role"] == "editor") == {0:39, 1:11}
        name = "maintained-" + ("new" if label == "candidate" else "old") + "-calls.json.gz"
        profile = {"raw_calls": name, "raw_calls_sha256": save(name, calls), "source_commit": commit, "tests_commit": commit,
                   "tests_tree": tree, "all_test_files": hashes, "tools": {"editor": expected, "scanner": sha(scanner.read_bytes()),
                   "cpp": sha(cpp.read_bytes())}, "counts": dict(role_counts), "all_subprocesses": len(calls),
                   "exit_status": run.returncode, "stdout_sha256": sha(run.stdout), "stderr_sha256": sha(run.stderr)}
        summary["profiles"][label] = profile
    summary.update(summary["profiles"]["candidate"], changed_test_sources=0, maintained_python_line_delta=0)
    save("maintained.json.gz", summary)
