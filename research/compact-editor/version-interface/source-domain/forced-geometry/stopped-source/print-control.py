"""Exercise both optional in-place publication decisions on one running GNU executable."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def check(work, editor):
    work.mkdir(parents=True, exist_ok=True)
    source = work / "source"
    c = work / "app.c"
    c.write_text('#include <stdio.h>\nint main(void) { puts("package"); return 0; }\n')
    subprocess.run(["cc", "-Wl,--enable-new-dtags,-rpath,$ORIGIN", "-o", source, c], check=True)
    original = source.read_bytes()
    result = {}
    for name, operation, dirty in [
        ("clear", ["--clear-symbol-version", "__absent_from_package__"], True),
        ("query", ["--print-os-abi"], False),
    ]:
        previous = []
        for printed in (False, True):
            f = work / (name + str(printed))
            shutil.copy2(source, f)
            os.utime(f, ns=(10**9, 10**9))
            flags = ["--print-interpreter"] if printed else []
            p = subprocess.run([editor, *flags, *operation, f], capture_output=True)
            assert p.returncode == 0 and p.stderr == b""
            assert (f.stat().st_mtime_ns != 10**9) == dirty
            assert f.read_bytes() == original and subprocess.check_output([f]) == b"package\n"
            lines = p.stdout.decode().splitlines()
            if printed:
                interp = subprocess.check_output([editor, "--print-interpreter", source]).decode().splitlines()
                assert len(interp) == 1 and lines == interp + previous
            previous = lines
            result[f.name] = [dirty, lines, hashlib.sha256(f.read_bytes()).hexdigest()]
    fail = ["--clear-symbol-version", "__absent_from_package__", "--output", work, source]
    plain = subprocess.run([editor, *fail], capture_output=True)
    printed = subprocess.run([editor, "--print-interpreter", *fail], capture_output=True)
    assert plain.returncode == printed.returncode == 1 and plain.stderr == printed.stderr
    assert plain.stdout == b"" and printed.stdout == subprocess.check_output([editor, "--print-interpreter", source])
    result["write-error"] = [plain.returncode, plain.stderr.decode().strip().replace(str(work), "DIR")]
    return result


if __name__ == "__main__":
    print(json.dumps(check(Path(sys.argv[1]), Path(sys.argv[2]).resolve()), indent=2))
