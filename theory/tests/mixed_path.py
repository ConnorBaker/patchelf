"""Check forced mode conversion against the three original ELF64 little-endian path rows."""
import re
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, linked_package, readings, run


def check(editor, root):
    source = linked_package(root, "A:B", "-Wl,-z,lazy")
    for name, provider in (("A", "libold.so"), ("B", "box")):
        (root / name).mkdir()
        (root / provider).rename(root / name / "libold.so")

    data = bytearray(source.read_bytes())
    sections = directory(data)[1]
    table, = (s for s in sections if s[1] == 6)
    rows = dynamic(data, table[4], table[5])
    a, = (index for tag, index in rows if tag == 29)
    start = sections[table[6]][4] + a
    assert data[start:start+4] == b"A:B\0"
    data[start+1] = 0
    spare = table[4] + 16*len(rows)
    assert spare+48 <= table[4]+table[5] and data[spare:spare+48] == bytes(48)
    struct.pack_into("<4Q", data, spare, 29, a+2, 15, a)
    source.write_bytes(data)

    guest = root / "guest"
    run("cc", "-x", "c", "-", "-ldl", "-o", guest, input=b"""
        #include <dlfcn.h>
        #include <stdio.h>
        int main(int argc, char **argv) {
            void *d = dlopen(argv[1], RTLD_LAZY);
            if (!d) { fprintf(stderr, "%s\\n", dlerror()); return 1; }
            int (*call)(void) = dlsym(d, "call"), (*alias)(void) = dlsym(d, "old.so");
            if (!call || !alias) return 1;
            printf("%d %d\\n", call(), alias());
            return 0;
        }""")

    def reads(file, tags, path, default, override):
        dynamic = run("readelf", "-dW", file).stdout
        assert b"NOW" not in dynamic
        assert re.search(rb"JUMP_SLOT\s+\S+\s+answer\b", run("readelf", "-rW", file).stdout)
        rows = re.findall(rb"\((RPATH|RUNPATH)\).*?\[(.*?)\]", dynamic)
        assert rows == list(zip(tags, (b"A", b"B", b"A")))
        assert run(editor, "--print-rpath", file).stdout == path+b"\n"
        assert run(editor, "--print-needed", file).stdout == b"libold.so\n"
        assert readings(file) == (b"libold.so",)*3
        for now in ([], ["LD_BIND_NOW=1"]):
            for search, value in (([], default), (["LD_LIBRARY_PATH="+str(root / "B")], override)):
                assert run("env", *now, *search, guest, file, cwd=root).stdout == value+b" 46\n"

    runpath, legacy = b"RUNPATH", b"RPATH"
    reads(source, [runpath, runpath, legacy], b"B", b"79", b"79")
    for name, tags, override in [(b"B", [runpath, legacy, legacy], b"79"), (b"A", [legacy]*3, b"31")]:
        outputs = []
        for edit in (["--set-rpath", name], ["--shrink-rpath"]):
            for flags in ([], ["--print-rpath"]):
                dest = root / f"{name.decode()}-{len(outputs)}"
                result = run(editor, *flags, "--force-rpath", *edit, "--output", dest, source, cwd=root)
                assert result.stdout == (name+b"\n" if flags else b"")
                outputs.append(dest)
        source = outputs[0]
        assert all(file.read_bytes() == source.read_bytes() for file in outputs[1:])
        reads(source, tags, b"A", b"31", override)


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        check(Path(sys.argv[1]).resolve(), Path(work))
