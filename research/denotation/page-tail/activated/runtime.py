"""Read the exported one-byte object in two fresh native activations."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

DLOPEN = "import ctypes,sys; print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]), 'sampled').value)"


def observe(source):
    with tempfile.TemporaryDirectory(prefix="patchelf-object-") as directory:
        path = Path(directory)/source.name
        shutil.copyfile(source, path)
        path.chmod(0o700)
        main = subprocess.run([path], timeout=10).returncode
        opened = subprocess.check_output([sys.executable, "-IS", "-c", DLOPEN, path], timeout=10)
        return [main, int(opened)]


if __name__ == "__main__":
    print(json.dumps({Path(p).name: observe(Path(p)) for p in sys.argv[1:]}))
