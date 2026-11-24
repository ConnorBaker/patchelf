import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def execute(binary, case):
    argv = (case / "args").read_text().splitlines()
    src = case / "original.so"
    result = (case / "seq.so").read_bytes()
    expected = subprocess.check_output([binary, "--print-rpath", src])
    provider = next((case / "moved/relocprobe.libs").iterdir())
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        package = root / "relocprobe"
        package.mkdir()
        out = package / "engine.so"
        for printing in (False, True):
            shutil.copyfile(src, out)
            cmd = [binary] + (["--print-rpath"] if printing else []) + argv
            run = subprocess.run(cmd, cwd=package, capture_output=True, check=True)
            assert run.stdout == (expected if printing else b"") and run.stderr == b""
            assert out.read_bytes() == result
        library = root / "relocprobe.libs"
        library.mkdir()
        use = [sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())", str(out)]
        missing = subprocess.run(use, capture_output=True)
        assert missing.returncode and provider.name.encode() in missing.stderr
        shutil.copyfile(provider, library / provider.name)
        assert subprocess.check_output(use) == b"73\n"
        print(binary.name, case.name, hashlib.sha256(result).hexdigest(), "stdout=original absent/present=missing/73")

def cases(root, work, shipped, proposed):
    import runpy
    builder = runpy.run_path(str(root / "research/compact-editor/version-interface/source-domain/wheels.py"))
    for one in (False, True):
        for stored in (False, True):
            case = work / (("single" if one else "default") + ("-resident" if stored else "-fresh"))
            case.mkdir(parents=True)
            _, donor = builder["make"](case, one, stored)
            old = builder["OLD"]
            new = old.replace(".so.1", "-" + builder["sha"](donor / old)[:8] + ".so.1")
            path = "$ORIGIN/../relocprobe.libs"
            original = case / "original.so"
            middle = case / "mid.so"
            shutil.copyfile(case / "engine.so", original)
            subprocess.run([shipped, "--force-rpath", "--set-rpath", path, "--output", middle, original], check=True)
            subprocess.run([shipped, "--replace-needed", old, new, "--output", case / "seq.so", middle], check=True)
            argv = ["--replace-needed", old, new, "--force-rpath", "--set-rpath", path, "engine.so"]
            (case / "args").write_text("\n".join(argv) + "\n")
            libs = case / "moved/relocprobe.libs"
            libs.mkdir(parents=True)
            shutil.copyfile(donor / old, libs / new)
            donor.rename(case / "withdrawn")
            for binary in (shipped, proposed):
                execute(binary, case)
