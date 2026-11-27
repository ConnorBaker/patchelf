"""Relocate a pathless AArch64 package, call its Nix zlib, then change its provider."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import ctypes
import platform
import shutil
import subprocess

from needed_version import upstream
from needed_wire import ENV, run, tags
from replacement_command import COMMAND, path

OLD = "libpatchelf-private-probe.so.1"
NEW = "libpatchelf-private-other.so.1"
RUNPATH = ":".join(["$ORIGIN/p", *(f"$ORIGIN/library-dir-{i:03}" for i in range(180))])
ZLIB = Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1")


def build(work, zlib):
    provider, main = work / "provider.c", work / "main.c"
    provider.write_text("""#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
extern const char *zlibVersion(void);
const char *package_version(void) {
    Dl_info z;
    if (!dladdr((void *)zlibVersion, &z)) return "unresolved";
    puts(z.dli_fname);
    return zlibVersion();
}
""")
    main.write_text("""#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
extern const char *package_version(void);
int main(void) { Dl_info i; if (!dladdr((void*)package_version, &i)) return 1; printf("%s %s\\n", package_version(), i.dli_fname); return 0; }
""")
    for name in [OLD, NEW]:
        run("cc", "-shared", "-fPIC", "-Wl,-soname," + name, "-Wl,-rpath," + str(zlib.parent),
            provider, zlib, "-o", work / name)
    program = work / "original"
    run("cc", "-fPIC", "-no-pie", "-Wl,-z,norelro,-z,max-page-size=65536,-z,common-page-size=65536,"
        "-z,noseparate-code,--hash-style=both,--spare-dynamic-tags=5,-z,now",
        main, work / OLD, "-ldl", "-o", program)
    assert path(program) == [] and path(work / OLD) == [str(zlib.parent).encode()]
    assert OLD.encode() in tags(program)[0] and b"libz.so.1" in tags(work / OLD)[0]
    return program


def dynstr(binary):
    line, = [row for row in run("readelf", "-SW", binary).stdout.splitlines() if b" .dynstr " in row]
    _, address, pos, size, *_ = line.split(b".dynstr")[1].split()
    assert int(address, 16) == tags(binary)[1]
    offset = int(pos, 16)
    return offset, binary.read_bytes()[offset:offset + int(size, 16)]


def unavailable(binary, name):
    p = subprocess.run([binary], cwd="/", env=ENV, capture_output=True)
    assert p.returncode == 127 and name.encode() in p.stderr, (p.returncode, p.stdout, p.stderr)


def execute(binary, provider, zlib, version):
    library, result = run(binary, cwd="/").stdout.decode().splitlines()
    reported, file = result.split(" ", 1)
    assert Path(library).samefile(zlib) and Path(file).samefile(provider) and reported == version


def check(tool, work, original, zlib, version, label):
    root = work / ("package-" + label)
    (root / "p").mkdir(parents=True)
    needed = tags(original)[0]
    out = root / "program"
    shutil.copy2(original, out)
    assert run(tool, "--set-rpath", RUNPATH, out).stdout == b""
    reply = run(tool, "--print-rpath", "--print-needed", "--set-rpath", RUNPATH,
                "--output", root / "printed", original)
    assert reply.stdout == b"\n" + b"".join(n + b"\n" for n in needed)
    assert out.read_bytes() == (root / "printed").read_bytes()
    assert run(tool, "--print-rpath", out).stdout == RUNPATH.encode() + b"\n" and path(out) == [RUNPATH.encode()]
    assert b"(RUNPATH)" in run("readelf", "-dW", out).stdout
    if label == "selected":
        offset, pool = dynstr(out)
        assert offset == original.stat().st_size and pool == dynstr(original)[1] + RUNPATH.encode() + b"\0"
    shutil.copy2(work / OLD, root / "p" / OLD)
    root = root.rename(work / ("moved-" + label))
    execute(root / "program", root / "p" / OLD, zlib, version)
    following = root / "following"
    run(tool, "--replace-needed", OLD, NEW, "--output", following, root / "program")
    assert tags(following)[0] == [NEW.encode() if n == OLD.encode() else n for n in needed]
    unavailable(following, NEW)
    shutil.copy2(work / NEW, root / "p" / NEW)
    execute(following, root / "p" / NEW, zlib, version)
    (root / "p" / NEW).unlink()
    unavailable(following, NEW)
    execute(root / "program", root / "p" / OLD, zlib, version)
    size = (root / "program").stat().st_size
    print(f"{label}: {original.stat().st_size} -> {size} bytes, zlib {version}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", type=Path, default=COMMAND)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--zlib", type=Path, default=ZLIB)
    args = parser.parse_args()
    assert platform.machine() == "aarch64", "requires a native AArch64 package"
    z = ctypes.CDLL(str(args.zlib))
    z.zlibVersion.restype = ctypes.c_char_p
    with TemporaryDirectory(prefix="elf-first-runpath-") as tmp:
        work = Path(tmp)
        original = build(work, args.zlib)
        unavailable(original, OLD)
        declined = work / "declined"
        old = subprocess.run([args.before, "--print-rpath", "--set-rpath", RUNPATH, "--output", declined, original],
                             capture_output=True, env=ENV)
        assert old.returncode == 1 and old.stdout == b"\n" and not declined.exists(), (old.returncode, old.stderr)
        for label, tool in [("selected", args.tool), ("upstream", args.upstream or upstream(work))]:
            check(tool, work, original, args.zlib, z.zlibVersion().decode(), label)
