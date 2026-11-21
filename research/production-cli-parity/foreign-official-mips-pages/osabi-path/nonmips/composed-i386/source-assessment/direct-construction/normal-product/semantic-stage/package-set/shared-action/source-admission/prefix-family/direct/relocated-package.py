"""Exercise the retained version-provider name after moving the installed package."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("editor", "qemu", "sysroot"):
    parser.add_argument(name, type=Path)
args = parser.parse_args()


def guest(exe, extra=()):
    cmd = [args.qemu, "-L", args.sysroot, *extra, exe]
    result = subprocess.run(cmd, env={"LC_ALL": "C"}, capture_output=True, text=True)
    return result.returncode, result.stdout, result.stderr


def role_names(exe):
    needed = subprocess.check_output([args.editor, "--print-needed", exe], text=True).splitlines()
    versions = subprocess.check_output(["readelf", "-VW", exe], text=True)
    assert "File: libq.so.6" in versions and "Name: GLIBC_2.0" in versions
    assert needed == ["libq.so.6"]


with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    original = subprocess.check_output(["git", "show", "2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
    assert original.index(b"libc.so.6\0") == 564 and original.count(b"libc.so.6\0") == 1
    src = root / "source"
    src.write_bytes(original.replace(b"libc.so.6\0", b"libq.so.6\0"))
    src.chmod(0o755)
    role_names(src)
    text = "$ORIGIN/lib/"
    assert len(text.encode()) == 12
    for force in (False, True):
        package = root / "initial"
        (package / "lib").mkdir(parents=True)
        shutil.copyfile(args.sysroot / "lib/libc.so.6", package / "lib/libq.so.6")
        assert guest(src, ["-E", "LD_LIBRARY_PATH=" + str(package / "lib")]) == (0, "Hello world\n", "")
        image = package / "hello"
        subprocess.run([args.editor, "--set-os-abi", "SYSV", *(["--force-rpath"] if force else []),
                        "--set-rpath", text, "--output", image, src], check=True)
        role_names(image)
        assert subprocess.check_output([args.editor, "--print-rpath", image], text=True).strip() == text
        assert guest(image) == (0, "Hello world\n", "")
        digest = hashlib.sha256(image.read_bytes()).hexdigest()
        relocated = root / ("forced package" if force else "ordinary package")
        package.rename(relocated)
        assert guest(relocated / "hello") == (0, "Hello world\n", "")
        (relocated / "lib/libq.so.6").unlink()
        code, _, reason = guest(relocated / "hello")
        assert code == 127 and "libq.so.6" in reason
        print(json.dumps(dict(forced=force, input=hashlib.sha256(src.read_bytes()).hexdigest(),
                              output=digest, original=0, installed=0, moved=0, withdrawn=127,
                              needed="libq.so.6", versionProvider="libq.so.6", version="GLIBC_2.0")))
