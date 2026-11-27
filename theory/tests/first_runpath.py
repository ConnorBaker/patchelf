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


def build(work, zlib, page=65536, relro=False, observer=False):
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
    main_source = """#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
extern const char *package_version(void);
int main(void) { Dl_info i; if (!dladdr((void*)package_version, &i)) return 1; printf("%s %s\\n", package_version(), i.dli_fname); return 0; }
"""
    if observer:
        main_source = main_source.replace("return 0;", "return *(volatile unsigned char *)0x500041;")
        main_source += 'static const char extra[528] __attribute__((used)) = {42};\n'
        main_source += r'asm(".pushsection .observer,\"a\",@progbits\n.byte 0x39\n.popsection");' + "\n"
    main.write_text(main_source)
    for name in [OLD, NEW]:
        run("cc", "-shared", "-fPIC", "-Wl,-soname," + name, "-Wl,-rpath," + str(zlib.parent),
            provider, zlib, "-o", work / name)
    program = work / "original"
    protection = "relro" if relro else "norelro"
    run("cc", "-fPIC", "-no-pie", f"-Wl,-z,{protection},-z,max-page-size={page},-z,common-page-size={page},"
        "-z,noseparate-code,--hash-style=both,--spare-dynamic-tags=5,-z,now",
        main, work / OLD, "-ldl", "-o", program)
    assert path(program) == [] and path(work / OLD) == [str(zlib.parent).encode()]
    assert OLD.encode() in tags(program)[0] and b"libz.so.1" in tags(work / OLD)[0]
    return program


def unavailable(binary, name):
    p = subprocess.run([binary], cwd="/", env=ENV, capture_output=True)
    assert p.returncode == 127 and name.encode() in p.stderr, (p.returncode, p.stdout, p.stderr)


def execute(binary, provider, zlib, version, *, status=0, env=ENV):
    call = subprocess.run([binary], cwd="/", env=env, capture_output=True)
    assert call.returncode == status, (binary, call.returncode, call.stderr)
    library, result = call.stdout.decode().splitlines()
    reported, file = result.split(" ", 1)
    assert Path(library).samefile(zlib) and Path(file).samefile(provider) and reported == version


def check(tool, work, original, zlib, version, label, successors=None, request=RUNPATH):
    root = work / ("package-" + label)
    (root / "p").mkdir(parents=True)
    needed = tags(original)[0]
    out = root / "program"
    shutil.copy2(original, out)
    assert run(tool, "--set-rpath", request, out).stdout == b""
    reply = run(tool, "--print-rpath", "--print-needed", "--set-rpath", request,
                "--output", root / "printed", original)
    assert reply.stdout == b"\n" + b"".join(n + b"\n" for n in needed)
    assert out.read_bytes() == (root / "printed").read_bytes()
    assert run(tool, "--print-rpath", out).stdout == request.encode() + b"\n" and path(out) == [request.encode()]
    assert b"(RUNPATH)" in run("readelf", "-dW", out).stdout
    shutil.copy2(work / OLD, root / "p" / OLD)
    root = root.rename(work / ("moved-" + label))
    execute(root / "program", root / "p" / OLD, zlib, version)
    for other, successor in successors or [(label, tool)]:
        following = root / ("following" if successor == tool else "following-" + other)
        run(successor, "--replace-needed", OLD, NEW, "--output", following, root / "program")
        assert tags(following)[0] == [NEW.encode() if n == OLD.encode() else n for n in needed]
        assert run(successor, "--print-rpath", following).stdout == request.encode() + b"\n"
        unavailable(following, NEW)
        shutil.copy2(work / NEW, root / "p" / NEW)
        execute(following, root / "p" / NEW, zlib, version)
        (root / "p" / NEW).unlink()
        unavailable(following, NEW)
        execute(root / "program", root / "p" / OLD, zlib, version)
    size = (root / "program").stat().st_size
    print(f"{label}: {original.stat().st_size} -> {size} bytes, zlib {version}")
    return root / "program"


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
        tools = [("selected", args.tool), ("upstream", args.upstream or upstream(work))]
        for page, relro in [(65536, False), (4096, True), (65536, True)]:
            layout = ("relro-" if relro else "norelro-") + str(page)
            package = work / layout
            package.mkdir()
            linked = build(package, args.zlib, page, relro)
            headers = run("readelf", "-lW", linked).stdout
            assert (b"GNU_RELRO" in headers) == relro
            alignments = {int(row.split()[-1], 16) for row in headers.splitlines() if row.lstrip().startswith(b"LOAD ")}
            assert alignments == {page}
            originals = [linked]
            if relro:
                padded = package / "with-trailing-bytes"
                shutil.copy2(linked, padded)
                with padded.open("ab") as output:
                    output.write(bytes((-linked.stat().st_size) % page))
                assert padded.stat().st_size > linked.stat().st_size
                originals.append(padded)
            for original in originals:
                unavailable(original, OLD)
                declined = package / "declined"
                old = subprocess.run([args.before, "--print-rpath", "--set-rpath", RUNPATH, "--output", declined, original],
                                     capture_output=True, env=ENV)
                assert old.returncode == 1 and old.stdout == b"\n" and not declined.exists(), (old.returncode, old.stderr)
                for label, tool in tools:
                    check(tool, package, original, args.zlib, z.zlibVersion().decode(),
                          layout + "-" + original.name + "-" + label, tools)
