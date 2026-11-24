"""Compare selected SHRINK + BUILD publication modes on the cache-bearing Nix libpng."""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
root = here.parents[6]
native = root/"editor/.lake/build/bin/patchelf"
cpp = Path(sys.argv[1])
baseline = "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
product = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"

def publications():
    assert sha(native.read_bytes()) == product and sha(cached.read_bytes()) == baseline
    flags = ["--no-clobber-old-sections","--allowed-rpath-prefixes",glibc,"--shrink-rpath","--build-resolution-cache"]
    before = data["canonical_cached"]["cache"]
    entries, = before
    assert entries[-2:] == ["",""] and len(entries[:-2]) == 8
    retained = [(key,file) for key,file in zip(entries[:-2:2],entries[1:-2:2]) if key != "libz.so.1"]
    assert len(retained) == 3
    print("editor", product, "cache builder", sha(cpp.read_bytes()), "cached input", baseline)
    print("flags", json.dumps(flags), "old path", original)
    outputs = set()
    for explicit in (False, True):
        for printing in (False, True):
            src, dest = w/"input.so", w/"output.so"
            src.write_bytes(cached.read_bytes())
            dest.write_bytes(b"preexisting destination")
            args = ["--output",dest,src] if explicit else [src]
            p = run(native,*(["--print-rpath"] if printing else []),*flags,*args)
            assert p.stderr == b"" and p.stdout == ((original+"\n").encode() if printing else b"")
            published = dest if explicit else src
            assert (sha(src.read_bytes()) == baseline) == explicit
            if not explicit:
                assert dest.read_bytes() == b"preexisting destination"
            assert run(native,"--print-rpath",published).stdout == (glibc+"\n").encode()
            observed = observe(published,system)
            descriptor, = observed["cache"]
            assert descriptor[-2:] == ["",""] and set(descriptor[:-2:2]) == {"libm.so.6","libc.so.6","ld-linux-aarch64.so.1"}
            assert list(zip(descriptor[:-2:2],descriptor[1:-2:2])) == retained
            contents = published.read_bytes()
            digest = sha(contents)
            outputs.add(contents)
            print("output" if explicit else "in-place", "print" if printing else "quiet", p.returncode, digest,
                  sha("\0".join(descriptor).encode()), observed["pixel"], observed["inflate"])
    assert len(outputs) == 1

def mixed_architecture():
    mixed, compatible, empty = (w/name for name in ("mixed", "compatible", "empty"))
    for path in (mixed, compatible, empty):
        path.mkdir()
    for directory_path, name, value in [(mixed, "helper", 31), (compatible, "test", 48)]:
        c_file = w/(name+".c")
        c_file.write_text(f"int {name}(void) {{ return {value}; }}")
        library = "lib"+name+".so"
        run("cc", "-shared", "-fPIC", c_file, "-Wl,-soname,"+library, "-o", directory_path/library)

    main, original_file, cached_file, result = (w/name for name in ("search.c", "program", "initial", "result"))
    main.write_text("int helper(void); int test(void);\n" + notes + """
int main(void) {
    dl_iterate_phdr(notes, "");
    printf("result %d\\n", helper()+test());
    return 0;
}
""")
    original_path = ":".join(map(str, (mixed, compatible, empty)))
    run("cc", main, "-L"+str(mixed), "-L"+str(compatible), "-lhelper", "-ltest", "-ldl",
        "-Wl,-rpath,"+original_path, "-o", original_file)
    run(cpp, "--build-resolution-cache", "--output", cached_file, original_file)
    source_bytes = cached_file.read_bytes()
    for foreign_present in (False, True):
        if foreign_present:
            (mixed/"libtest.so").symlink_to(root/"tests/endianness/ppc64le/libtest.so")
        run(native, "--shrink-rpath", "--build-resolution-cache", "--allowed-rpath-prefixes", w,
            "--output", result, cached_file)
        assert cached_file.read_bytes() == source_bytes
        assert run(native, "--print-rpath", result).stdout == f"{mixed}:{compatible}\n".encode()
        raw = result.read_bytes()
        offset = directory(raw)[2][b".note.nixos.ldcache"][2][4]
        namesz, size, kind = struct.unpack_from("<III", raw, offset)
        assert (namesz, kind) == (6, 0x63a86cb6)
        desc = raw[offset+20:offset+20+size]
        assert run(result).stdout.decode().splitlines() == ["cache "+desc.hex(), "result 79"]
        terms = desc.decode().removesuffix("\0\0").split("\0")
        entries = dict(zip(terms[::2], terms[1::2], strict=True))
        places = (mixed, compatible) if foreign_present else (compatible,)
        assert entries["libtest.so"].split(":") == ["="+str(path/"libtest.so") for path in places]
        print("foreign libtest", foreign_present, "cached candidates", len(places), "running result", 79)


# Share precisely the preparation and observer used by the historical late/replay.py.
prep = here.parent/"nix.py"
source = prep.read_text().split("    requests=",1)[0]
sys.argv = [str(prep),str(native),str(native),str(cpp),str(here),str(root)]
exec(compile(source+"    publications()\n    mixed_architecture()\n", str(prep), "exec"), globals())
