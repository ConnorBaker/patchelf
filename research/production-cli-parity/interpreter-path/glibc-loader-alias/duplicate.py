"""Compare Linux's first interpreter with glibc's registered name on a duplicate-header main."""
import json
import os
import platform
import struct
import subprocess
import tempfile
from pathlib import Path

from replay import interp, named_interp


def check():
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="patchelf-two-interpreters-") as tmp:
        work = Path(tmp)
        a, b = work / "A", work / "B"
        probe = work / "guest"
        loader_file = Path("/bin/sh").read_bytes()
        _, pos, _, size = interp(loader_file)
        loader = Path(os.fsdecode(loader_file[pos:pos+size-1])).resolve(strict=True)
        subprocess.run(["cc", here/"lookup.c", "-x", "c", "-", "-ldl", "-no-pie",
                        "-Wl,--dynamic-linker="+str(b), "-o", probe],
                       input=f'const char alias[] = {json.dumps(str(a))};'.encode(), check=True)
        original = probe.read_bytes()
        ph, = struct.unpack_from("<Q", original, 32)
        stride, count = struct.unpack_from("<HH", original, 54)
        rows = [(off, struct.unpack_from("<II6Q", original, off))
                for off in range(ph, ph + stride*count, stride)]
        [stack] = [off for off, r in rows if r[0] == 0x6474e551]
        first, start, va, size = interp(original)
        assert first < stack and named_interp(original)[1] == os.fsencode(b)+b"\0"
        assert original[start:start+size] == named_interp(original)[1]
        off = original.index(os.fsencode(a)+b"\0")
        [alias] = [r[3]+off-r[2] for _, r in rows if r[0] == 1 and r[2] <= off and off+size <= r[2]+r[5]]
        assert alias != va
        duplicated = bytearray(original)
        struct.pack_into("<II6Q", duplicated, stack, 3, 4, off, alias, alias, size, size, 1)
        results = {}
        for case, image in [("single", original), ("duplicate", duplicated)]:
            assert interp(image) == interp(original) and named_interp(image) == named_interp(original)
            probe.write_bytes(image)
            assert not a.exists() and not b.exists()
            b.symlink_to(loader)
            result = subprocess.run([probe, a, b], capture_output=True, text=True, check=True, timeout=5)
            results[case] = result.stdout.splitlines()
            assert not b.exists()  # The guest withdrew B before testing either name.
        assert results == {"single": ["absent", "loaded"], "duplicate": ["loaded", "absent"]}
        print(json.dumps({"host": platform.machine(), "libc": platform.libc_ver(), "lookup": ["A", "B"],
                          "results": results}, indent=2))


if __name__ == "__main__":
    check()
