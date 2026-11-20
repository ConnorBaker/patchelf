"""Two ordinary linked consumers with opposite orders of unversioned imports."""
import argparse
import ctypes
import os
from pathlib import Path
import subprocess
import tempfile


def compile_dso(work, name, source, flags):
    subprocess.run(["cc", "-fPIC", "-shared", "-nostdlib", "-Wl,--hash-style=both", "-x", "c", "-",
                    *flags, "-o", name], input=source, text=True, cwd=work, check=True)


def compare(lean, libraries):
    with tempfile.TemporaryDirectory(prefix="patchelf-import-order-") as tmp:
        work = Path(tmp)
        compile_dso(work, "libprovider.so", "int package_first(void){return 41;} int package_other(void){return 42;}",
                    ["-Wl,-soname,libprovider.so"])
        files = []
        for order in [("first", "other"), ("other", "first")]:
            consumer = work / (order[0] + ".so")
            source = """extern int package_first(void), package_other(void);
typedef int (*Function)(void);
static Function const functions[] = {package_%s, package_%s};
int result(int i){return functions[i]();}
""" % order
            compile_dso(work, consumer.name, source, ["-L.", "-lprovider", "-Wl,-rpath,$ORIGIN", "-Wl,-soname,libconsumer.so"])
            call = ctypes.CDLL(str(consumer)).result
            values = [call(0), call(1)]
            assert values == ([41, 42] if order[0] == "first" else [42, 41])
            print(order, values, flush=True)
            files.append(consumer)
        subprocess.run([lean, "-DwarningAsError=true", "--run", Path(__file__).with_name("ImportOrder.lean"), *files],
                       env={**os.environ, "LEAN_PATH": str(libraries)}, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("libraries", type=Path)
    args = parser.parse_args()
    compare(args.lean.resolve(), args.libraries.resolve())
