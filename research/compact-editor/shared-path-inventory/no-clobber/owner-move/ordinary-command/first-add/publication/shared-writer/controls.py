"""Run with the selected native and the optional-writer native, as an ordinary user."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(native, root, equal_writes):
    root.mkdir()
    source = root / "input.c"
    source.write_text('extern int puts(const char *);\nint value(void) { puts("published path"); return 43; }\n')
    def run(args):
        return subprocess.run(args, cwd=root, capture_output=True, text=True, env=env)

    env = os.environ.copy()
    env.pop("PATCHELF_DEBUG", None)
    original, empty = root / "original.so", root / "empty.so"
    for target, flags in [(original, ["-Wl,--enable-new-dtags,-rpath,/old"]), (empty, [])]:
        run(["cc", "-fPIC", "-shared", *flags, "-o", target.name, source.name]).check_returncode()
    (root / "value").write_bytes(b"/new")
    observations = {}
    for label, printing, path, readonly in [
        ("literal", False, "/new", False), ("print", True, "/new", False),
        ("indirect", True, "@value", False), ("missing", True, "@missing", False),
        ("denied", True, "@value", True),
    ]:
        target = root / (label + ".so")
        shutil.copyfile(original, target)
        target.chmod(0o444 if readonly else 0o755)
        args = ["--print-rpath"] if printing else []
        call = run([native, *args, "--set-rpath", path, target.name])
        query = run([native, "--print-rpath", target.name])
        query.check_returncode()
        load = run([sys.executable, "-c",
                    "import ctypes,sys; assert ctypes.CDLL(sys.argv[1]).value()==43", target])
        load.check_returncode()
        failed = readonly or label == "missing"
        assert call.returncode == int(failed) and query.stdout == ("/old\n" if failed else "/new\n")
        assert call.stdout == ("/old\n" if printing and label != "missing" else "")
        assert ("permission denied" in call.stderr if readonly else
                ("missing" in call.stderr if label == "missing" else call.stderr == ""))
        assert (digest(target) == digest(original)) == failed
        observations[label] = [call.returncode, call.stdout, call.stderr, query.stdout, digest(target)]
    assert len({observations[k][-1] for k in ["literal", "print", "indirect"]}) == 1
    for flag in ["--add-rpath", "--set-rpath"]:
        target = root / "unchanged.so"
        target.unlink(missing_ok=True)
        shutil.copyfile(empty, target)
        target.chmod(0o444)
        call = run([native, flag, "", target.name])
        assert call.returncode == int(equal_writes) and ("permission denied" in call.stderr) == equal_writes
        assert digest(target) == digest(empty)
        observations[flag] = [call.returncode, call.stdout, call.stderr, digest(target)]
    return {"native": digest(native), "observations": observations}


if __name__ == "__main__":
    shipped, optional = map(lambda s: Path(s).resolve(), sys.argv[1:])
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        print(json.dumps({"selected": check(shipped, root/"selected", False),
                          "joint": check(optional, root/"joint", True)}, indent=2))
