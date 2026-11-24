"""Check both library calls when shrinking a linked package; isolate the prefix restriction."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def check(tool, root, law=None):
    env = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    def run(*args, source=None):
        return subprocess.run(args, input=source, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              env=env, cwd=root, check=True).stdout
    a, b, dead = (root / n for n in ("a", "b", "unused"))
    for d in (a, b, dead):
        d.mkdir()
    for d, sym, value in ((a, "first", 17), (a, "second", 31), (b, "first", 29), (b, "second", 43)):
        name = "lib" + sym + ".so"
        run("cc", "-fPIC", "-shared", "-x", "c", "-", "-Wl,-soname," + name, "-o", d/name,
            source=f"int {sym}(void) {{return {value};}}".encode())
    # In the mixed case b owns the first usable "second"; otherwise both names are consumed by a.
    for mixed in (False, True):
        if mixed:
            (a/"libsecond.so").unlink()
        path = ":".join(map(str, (dead, a, b, a)))
        exe = root/("mixed" if mixed else "same")
        run("cc","-x","c","-","-x","none","-L"+str(b),"-lfirst","-lsecond","-Wl,-rpath,"+path,"-o",exe,
            source=b'#include <stdio.h>\nint first(void),second(void);int main(void){printf("%d %d\\n", first(),second());}')
        before = run(exe)
        expected = b"17 43\n" if mixed else b"17 31\n"
        assert before == expected
        out, printed, restricted = (root/n for n in ("out","printed","restricted"))
        assert run(tool,"--shrink-rpath","--output",out,exe) == b""
        assert run(tool,"--print-rpath","--shrink-rpath","--output",printed,exe) == os.fsencode(path)+b"\n"
        assert out.read_bytes() == printed.read_bytes()
        for output in (out, printed):
            output.chmod(0o755)
            assert run(output) == expected
        kept = os.fsencode(str(a) + (":"+str(b) if mixed else ""))
        assert run(tool,"--print-rpath",out) == kept + b"\n"
        if law:
            names = run(tool, "--print-needed", exe).decode().splitlines()
            print(run("lean", "--run", law, exe, path, os.fsdecode(kept), *names).decode().strip())
        run(tool,"--allowed-rpath-prefixes",b,"--shrink-rpath","--output",restricted,exe)
        restricted.chmod(0o755)
        assert run(tool,"--print-rpath",restricted) == os.fsencode(b)+b"\n"
        assert run(restricted) == b"29 43\n"
        print(exe.name, "unchanged", before.decode().strip(), "restricted 29 43",
              "surviving directories", "a:b" if mixed else "a")


if __name__ == "__main__":
    tool = Path(sys.argv[1]).resolve()
    assert hashlib.sha256(tool.read_bytes()).hexdigest() == "68f31e0690665445e89d584c5a2c3c79913b6cfbac7e2c6643e07f2372a04e74"
    with tempfile.TemporaryDirectory(prefix="first-provider-package-") as work:
        check(tool, Path(work), Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None)
