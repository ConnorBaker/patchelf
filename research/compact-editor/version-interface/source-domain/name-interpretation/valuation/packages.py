"""Compare actual SHRINK and the installed package before and after the file action."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

work = Path(sys.argv[1]).resolve()
candidate = work / "editor/.lake/build/bin/patchelf"
stock = Path(sys.argv[2])
installed_patchelf = Path("/nix/store/06vv1xkkvplq5jsbdl7kwacs2ll47myl-patchelf-0.15.2/bin/patchelf")
installed_zlib = Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1.3.2")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def consume(file, library):
    if library:
        program = """
import ctypes, sys
library = ctypes.CDLL(sys.argv[1])
library.zlibVersion.restype = ctypes.c_char_p
print(library.zlibVersion().decode())
"""
        command = [sys.executable, "-c", program, file]
    else:
        command = [file, "--version"]
    return subprocess.check_output(command, text=True).strip()


cases = []
for number, installed in enumerate([installed_zlib, installed_patchelf]):
    root = work / f"package-{number}"
    destination = root / "moved"
    destination.mkdir(parents=True)
    original_path = subprocess.check_output([installed_patchelf, "--print-rpath", installed]).strip()
    for altered in [False, True]:
        label = "changed" if altered else "same"
        source = root / (label + "-src")
        shutil.copy2(installed, source)
        source.chmod(0o755)
        if altered:
            prefixed = b"/does-not-exist-before-nix-fixup:" + original_path
            subprocess.run([installed_patchelf, "--set-rpath", prefixed, source], check=True)
        before = consume(source, installed == installed_zlib)
        print(number, label, digest(source), "before", before)
        outputs = []
        for index, editor in enumerate([stock, candidate]):
            output = destination / f"{label}{index}"
            shutil.copy2(source, output)
            os.utime(output, (946684800, 946684800))
            subprocess.run([editor, "--shrink-rpath", output], check=True)
            assert subprocess.check_output([editor, "--print-rpath", output]).strip() == original_path
            assert (output.stat().st_mtime_ns != 946684800000000000) == altered
            after = consume(output, installed == installed_zlib)
            assert after == before
            print(number, label, "after", index, digest(output), after)
            outputs.append(output)
        assert outputs[0].read_bytes() == outputs[1].read_bytes()
        cases.append(f"{source}\t{outputs[1]}")

(work / "manifest").write_text("\n".join(cases) + "\n")
