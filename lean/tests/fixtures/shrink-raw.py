"""Exercise the kernel pathname bytes, dynamic strings and actual DSO consumer."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

binary = Path(os.environ["PATCHELF_BIN"]).resolve()
oracle = Path(os.environ.get("PATCHELF_C_BIN", "/missing")).resolve()
tools = [binary] + ([oracle] if oracle.is_file() else [])
cc = os.environ.get("CC", "cc")
foreign = (Path(__file__).resolve().parents[3] / "tests/endianness/ppc64").resolve()

with tempfile.TemporaryDirectory(prefix="shrink-raw-") as tmp:
    root = Path(tmp)
    def run(argv, check=True):
        return subprocess.run(argv, cwd=root, capture_output=True, check=check)
    def observe(tool, file):
        return run([tool, "--print-rpath", "--print-needed", file]).stdout
    def has_row(file):
        return b"(RUNPATH)" in run(["readelf", "-dW", file]).stdout

    (root/"provider.c").write_text("int shade(void) { return 17; }\n")
    (root/"user.c").write_text("extern int shade(void); int query(void) { return shade(); }\n")
    (root/"load.c").write_text("""
#include <dlfcn.h>
int main(int argc, char **argv) {
    void *dso = argc == 2 ? dlopen(argv[1], RTLD_NOW) : 0;
    if (!dso) return 3;
    int (*query)(void) = (int (*)(void))dlsym(dso, "query");
    return !query || query() != 17;
}
""")
    run([cc, "load.c", "-o", "load", "-ldl"])
    name = b"libshade_\xff.so"
    missing = os.fsencode(root/"missing")
    directory = os.fsencode(root) + b"/lib_\xfe"
    os.mkdir(directory)
    provider = directory + b"/" + name
    run([cc, "-shared", "-fPIC", "-nostdlib", "provider.c", b"-Wl,-soname," + name, "-o", provider])
    old = missing + b":" + directory
    run([cc, "-shared", "-fPIC", "-nostdlib", "user.c", b"-L" + directory, b"-l:" + name,
         b"-Wl,--enable-new-dtags,-rpath," + old, "-o", "source.so"])
    assert run(["./load", "./source.so"]).returncode == 0
    original = (root/"source.so").read_bytes()
    for tool in tools:
        assert observe(tool, "source.so") == old + b"\n" + name + b"\n"
        run([tool, "--shrink-rpath", "--output", "target.so", "source.so"])
        assert observe(tool, "target.so") == directory + b"\n" + name + b"\n"
        assert has_row("target.so") and run(["./load", "./target.so"]).returncode == 0
        run([tool, "--shrink-rpath", "--allowed-rpath-prefixes", "/excluded",
             "--output", "target.so", "source.so"])
        assert observe(tool, "target.so") == b"\n" + name + b"\n" and has_row("target.so")
        assert run(["./load", "./target.so"], check=False).returncode == 3
        # Prefixes are counted literal argv bytes. Partial directory names
        # match, an empty prefix admits all, and @ does not read a file.
        for prefixes, expected in [(directory, directory), (directory[:-2], directory),
                                   (directory.replace(b"\xfe", "�".encode()), b""),
                                   (b"@missing-prefix-file", b""), (b":/excluded", directory),
                                   (b"/excluded:", b""), (b"", directory)]:
            run([tool, "--shrink-rpath", "--allowed-rpath-prefixes", prefixes,
                 "--output", "target.so", "source.so"])
            assert observe(tool, "target.so") == expected+b"\n"+name+b"\n", prefixes
            assert run(["./load", "./target.so"], check=False).returncode == (0 if expected else 3)
        run([tool, "--remove-rpath", "--output", "target.so", "source.so"])
        assert not has_row("target.so")
        assert (root/"source.so").read_bytes() == original

    shutil.copyfile(root/"source.so", root/"legacy.so")
    run([binary, "shrink-rpath", "legacy.so"])
    assert observe(binary, "legacy.so") == directory + b"\n" + name + b"\n"
    assert run(["./load", "./legacy.so"]).returncode == 0

    # The byte bridge treats only an absent candidate as a miss. A directory
    # read errors, and an incomplete ELF header must fail before publication.
    os.unlink(provider)
    for make, remove in [(lambda: os.mkdir(provider), lambda: os.rmdir(provider)),
                         (lambda: Path(os.fsdecode(provider)).write_bytes(b"short"), lambda: os.unlink(provider))]:
        make()
        r = run([binary, "--shrink-rpath", "--output", "failed.so", "source.so"], check=False)
        assert r.returncode != 0 and not (root/"failed.so").exists()
        assert (root/"source.so").read_bytes() == original
        remove()

    # A big-endian input uses the class reader, which must hand the same raw
    # dependency bytes and its original two machine bytes to the resolver.
    changed = b"libtest.s\xff"
    run([binary, "--set-rpath", root, "--output", "foreign", foreign/"main"])
    data = (root/"foreign").read_bytes()
    assert b"libtest.so\0" in data
    (root/"foreign").write_bytes(data.replace(b"libtest.so\0", changed+b"\0"))
    shutil.copyfile(foreign/"libtest.so", root/os.fsdecode(changed))
    for tool in tools:
        run([tool, "--shrink-rpath", "--output", "foreign-out", "foreign"])
        assert observe(tool, "foreign-out") == os.fsencode(root) + b"\n" + changed + b"\n"
    shutil.copyfile(foreign/"libtest.so", os.fsdecode(directory + b"/libtest.so"))
    run([binary, "--set-rpath", directory, "--output", "foreign-prefixed", foreign/"main"])
    for tool in tools:
        run([tool, "--shrink-rpath", "--allowed-rpath-prefixes", directory,
             "--output", "foreign-out", "foreign-prefixed"])
        assert observe(tool, "foreign-out") == directory + b"\nlibtest.so\n"
