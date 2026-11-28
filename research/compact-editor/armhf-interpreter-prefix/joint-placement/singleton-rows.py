"""Run the same-name pair and the selected singleton on an upstream MIPSel guest."""
import argparse
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
prior = runpy.run_path(str(here / "role-reading.py"))


def check(work, lean, qemu, libs):
    run, env = prior["build_readers"](work, lean)
    guest_lib = work / "root/lib"
    guest_lib.mkdir(parents=True)
    for name in ("ld.so.1", "libc.so.6"):
        shutil.copy2(libs / name, guest_lib / name)
    original = work / "subscriber"
    data = bytearray(prior["stock"].read_bytes())
    assert struct.unpack_from("<II", data, 84) == (3, 340)
    # Replace the upstream guest's main with a read of the first PT_INTERP's
    # original p_offset at VA 0x400058. Return 0 iff its value is still 340.
    words = (0x3c080040, 0x8d020058, 0, 0x38420154, 0x0002102b, 0x03e00008, 0)
    struct.pack_into("<7I", data, 0x510, *words)
    original.write_bytes(data)
    run(lean, "-DwarningAsError=true", "--run", here / "SingletonRows.lean", original, env=env)
    for suffix, expected in [("", 0), (".singleton", 0), (".pair", 1)]:
        out = original.with_name(original.name + suffix)
        out.chmod(0o755)
        proc = subprocess.run([qemu, "-L", guest_lib.parent, out], cwd=work, capture_output=True)
        assert proc.returncode == expected and proc.stderr == b"", (out.name, proc)
        print(out.name, "guest exit", proc.returncode)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--qemu", required=True, type=Path)
    parser.add_argument("--mipsel-libs", required=True, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-singleton-rows-") as scratch:
        check(Path(scratch), args.lean, args.qemu.resolve(), args.mipsel_libs.resolve())
