"""Compare dependency requests with version requirements on an upstream-built cache."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

editor = Path(sys.argv[1]).resolve()


def version_requirements(path):
    rows = subprocess.check_output(["readelf", "-VW", path], text=True).splitlines()
    return [row.split("File: ", 1)[-1].split("  Cnt:")[0]
            if "File: " in row else row.split("Name: ", 1)[-1].split("  Flags:")[0]
            for row in rows if "File: " in row or "Name: " in row]


with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    orig, cache, dst = [folder / name for name in ("original", "cached", "delivered")]
    member = "471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"
    orig.write_bytes(gzip.decompress(subprocess.check_output(["git", "show", member])))
    subprocess.run([editor, "--build-resolution-cache", "--output", cache, orig], check=True)
    versions = version_requirements(orig)
    assert versions == ["libc.so.6", "GLIBC_2.3.4", "GLIBC_2.0", "GLIBC_2.34"]
    assert version_requirements(cache) == versions
    for remove in [("libfoo.so",), ("libc.so.6",), ("libfoo.so", "libc.so.6"),
                   ("absent", "libc.so.6"), ("absent",)]:
        flags = [word for name in remove for word in ("--remove-needed", name)]
        subprocess.run([editor, *flags, "--output", dst, cache], check=True)
        needed = subprocess.check_output([editor, "--print-needed", dst], text=True).splitlines()
        assert needed == [name for name in ("libfoo.so", "libc.so.6") if name not in remove]
        assert version_requirements(dst) == versions
        identical = dst.read_bytes() == cache.read_bytes()
        assert identical == (remove == ("absent",))
        named_cache = ".note.nixos.ldcache" in subprocess.check_output(["readelf", "-SW", dst], text=True)
        assert named_cache == identical
        print(json.dumps(dict(remove=remove, needed=needed, versionRequirements=versions,
                              namedCache=named_cache, originalBytes=identical)))
