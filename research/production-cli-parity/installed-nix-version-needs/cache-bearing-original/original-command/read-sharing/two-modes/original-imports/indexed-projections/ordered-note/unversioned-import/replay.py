"""Compare an unversioned PLT use under the native loader and the frozen Lean import reader."""
import argparse
import ctypes
import os
from pathlib import Path
import subprocess
import tempfile

def build(work):
    for name, source, extra in [
        ("provider", "int package_value(void) { return 42; }", []),
        ("consumer", "extern int package_value(void); int result(void) { return package_value(); }",
         ["-L.", "-lprovider", "-Wl,-rpath,$ORIGIN"]),
    ]:
        subprocess.run(["cc", "-x", "c", "-", "-fPIC", "-shared", "-nostdlib",
                        "-Wl,--hash-style=both", f"-Wl,-soname,lib{name}.so",
                        *extra, "-o", f"lib{name}.so"], cwd=work, input=source, text=True, check=True)
    return work / "libconsumer.so"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--lean-path", type=Path, required=True)
    args = parser.parse_args()
    probe = Path(__file__).with_name("UnversionedImport.lean").resolve()
    with tempfile.TemporaryDirectory(prefix="unversioned-import-") as tmp:
        lib = build(Path(tmp))
        dynamic = subprocess.check_output(["readelf", "-dW", lib], text=True)
        relocs = subprocess.check_output(["readelf", "-rW", lib], text=True)
        assert "libprovider.so" in dynamic and "(VERSYM)" not in dynamic
        assert "JUMP_SLOT" in relocs and "package_value" in relocs
        assert ctypes.CDLL(str(lib), mode=os.RTLD_LAZY | os.RTLD_LOCAL).result() == 42
        print("Native provider returned 42 through the unversioned PLT import.", flush=True)
        subprocess.run([args.lean.resolve(), "-DwarningAsError=true", "--run", probe, lib],
                       env={**os.environ, "LEAN_PATH": str(args.lean_path.resolve())}, check=True)
