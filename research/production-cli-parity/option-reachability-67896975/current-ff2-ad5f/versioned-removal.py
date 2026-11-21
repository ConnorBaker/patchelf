"""Compare dependency requests with version requirements on an upstream-built cache."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("reference", type=Path)
parser.add_argument("qemu", nargs="?", type=Path)
parser.add_argument("sysroot", nargs="?", type=Path)
parser.add_argument("--editor", type=Path, help="editor under test, defaults to the reference")
args = parser.parse_args()
if (args.qemu is None) != (args.sysroot is None):
    parser.error("supply both qemu and sysroot for guest checks")
reference = args.reference.resolve()
editor = (args.editor or reference).resolve()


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
    subprocess.run([reference, "--build-resolution-cache", "--output", cache, orig], check=True)
    versions = version_requirements(orig)
    assert versions == ["libc.so.6", "GLIBC_2.3.4", "GLIBC_2.0", "GLIBC_2.34"]
    assert version_requirements(cache) == versions
    def guest(path):
        qemu, sysroot = args.qemu, args.sysroot
        clean = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "QEMU_SET_ENV")}
        proc = subprocess.run([qemu, "-L", sysroot, "-E", "LD_LIBRARY_PATH=" + str(folder), path],
                              capture_output=True, text=True, env=clean)
        return proc.returncode, proc.stderr.replace(str(folder), "<package>").strip()

    with_guest = args.qemu is not None
    if with_guest:
        for name in ("libfoo", "libbar"):
            path = "471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/"
            (folder / (name + ".so")).write_bytes(gzip.decompress(subprocess.check_output(
                ["git", "show", path + name + ".gz"])))
        orig.chmod(0o755)
        assert guest(orig) == guest(cache) == (46, "")
    for remove in [("libfoo.so",), ("libc.so.6",), ("libfoo.so", "libc.so.6"),
                   ("absent", "libc.so.6"), ("absent",)]:
        flags = [word for name in remove for word in ("--remove-needed", name)]
        subprocess.run([editor, *flags, "--output", dst, cache], check=True)
        needed = subprocess.check_output([reference, "--print-needed", dst], text=True).splitlines()
        assert needed == [name for name in ("libfoo.so", "libc.so.6") if name not in remove]
        assert version_requirements(dst) == versions
        identical = dst.read_bytes() == cache.read_bytes()
        assert identical == (remove == ("absent",))
        named_cache = ".note.nixos.ldcache" in subprocess.check_output(["readelf", "-SW", dst], text=True)
        assert named_cache == identical
        result = dict(remove=remove, needed=needed, versionRequirements=versions,
                      namedCache=named_cache, originalBytes=identical)
        if with_guest:
            code, err = guest(dst)
            assert code == (127 if "libfoo.so" in remove else 46)
            if remove == ("libfoo.so",):
                assert "undefined symbol: foo" in err
            if not needed:
                assert "needed != NULL" in err
            result.update(guestExit=code, guestError=err)
        print(json.dumps(result))
