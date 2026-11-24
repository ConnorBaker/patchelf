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

def predicted_files(source, allowed):
    """Predict the two files for the observed middle cache row and one allowed directory."""
    header, programs, named = directory(source)
    program_table, section_table = header[4:6]
    program_count, section_count, string_index = header[9], header[11], header[12]
    section_name = b".note.nixos.ldcache"
    strings = struct.unpack_from("<II4QII2Q", source, section_table+64*string_index)
    name_pool = source[strings[4]:strings[4]+strings[5]]
    elected = []
    for at in range(section_table, section_table+64*section_count, 64):
        index, = struct.unpack_from("<I", source, at)
        assert index < len(name_pool)
        if name_pool[index:].split(b"\0", 1)[0] == section_name:
            elected.append(at)
    if len(elected) != 1:
        raise ValueError("expected one named cache section")
    _, note_header, note = named[section_name]
    assert elected[0] == note_header
    offset, length = note[4:6]
    [(carrier_header, carrier)] = [(at, row) for at, row in programs if row[0] == 4]
    assert carrier[2] == offset and carrier[5] == length
    assert note_header != section_table + 64*(section_count-1)
    shrunk = bytearray(source)
    for start, size in [(carrier_header, 56), (offset, length), (note_header, 64)]:
        shrunk[start:start+size] = bytes(size)

    dyn = named[b".dynamic"][2]
    pool = named[b".dynstr"][2][4]
    rows = []
    for tag, index in struct.iter_unpack("<qQ", source[dyn[4]:dyn[4]+dyn[5]]):
        if tag == 0:
            break
        if tag in (1, 29):
            value = source[pool+index:].split(b"\0", 1)[0]
            rows.append((tag, index, value))
    [(path_index, old)] = [(idx, value) for tag, idx, value in rows if tag == 29]
    [target] = [part for part in old.split(b":") if part.startswith(allowed)]
    needed = [value for tag, _, value in rows if tag == 1]
    assert len(needed) == len(set(needed)) and os.access(target, os.X_OK)
    assert not os.path.exists(target+b"/glibc-hwcaps") and len(target) < len(old)
    candidates = [(name, target+b"/"+name) for name in sorted(needed) if os.access(target+b"/"+name, os.R_OK)]
    headers = []
    for _, path in candidates:
        with open(path, "rb") as library:
            headers.append(library.read(52))
    assert any(h[:5] == source[:5] and h[18:20] == source[18:20] for h in headers)
    shrunk[pool+path_index:pool+path_index+len(old)] = (target+b"\0").ljust(len(old), b"X")
    desc = b"".join(name+b"\0="+path+b"\0" for name, path in candidates)+b"\0"

    def aligned(n, alignment):
        return (n+alignment-1)//alignment*alignment

    payload = struct.pack("<III", 6, len(desc), 0x63a86cb6)+b"NixOS\0\0\0"+desc.ljust(aligned(len(desc), 4), b"\0")
    loads = [row for _, row in programs if row[0] == 1]
    assert loads[0][2:4] == (0, 0) and all(row[0] != 6 for _, row in programs)
    page = max(size for size in (4096, 8192, 16384, 32768, 65536)
               if all(row[2] % size == row[3] % size for row in loads))
    start = aligned(max(len(source), *(row[3]+row[6] for row in loads)), page)
    body = start+56*(program_count+2)
    extent = body-start+len(payload)
    program = struct.Struct("<II6Q").pack
    table = shrunk[program_table:program_table+56*program_count]
    table += program(1, 4, start, start, start, extent, extent, page)
    table += program(4, 4, body, body, body, len(payload), len(payload), 4)
    final = shrunk.ljust(start, b"\0")+table+payload

    spelling = name_pool.index(section_name+b"\0")
    new_directory = aligned(len(final), 8)
    final.extend(bytes(new_directory-len(final))+shrunk[section_table:section_table+64*section_count])
    final.extend(struct.pack("<II4QII2Q", spelling, 7, 2, body, body, len(payload), 0, 0, 4, 0))
    struct.pack_into("<QQ", final, 32, start, new_directory)
    struct.pack_into("<H", final, 56, program_count+2)
    struct.pack_into("<H", final, 60, section_count+1)
    return shrunk, final


def check_predictions():
    for allowed, provider in [(glibc, system), (libdir, first)]:
        shrunk, final = predicted_files(cached.read_bytes(), os.fsencode(allowed))
        flags = ["--no-clobber-old-sections", "--allowed-rpath-prefixes", allowed, "--shrink-rpath"]
        out = w/"forecast-check.so"
        run(native, *flags, "--output", out, cached)
        assert out.read_bytes() == shrunk
        run(native, *flags, "--build-resolution-cache", "--output", out, cached)
        assert out.read_bytes() == final
        observed = observe(out, provider)
        print("forecast", allowed, sha(shrunk), sha(final), observed["pixel"])


def check_name_election():
    source = cached.read_bytes()
    sections = directory(source)[2]
    comment_header = sections[b".comment"][1]
    cache_spelling = sections[b".note.nixos.ldcache"][2][0]
    case, output = w/"reindexed.so", w/"reindexed-output.so"
    for index in [cache_spelling+1, cache_spelling]:
        changed = bytearray(source)
        struct.pack_into("<I", changed, comment_header, index)
        case.write_bytes(changed)
        output.write_bytes(b"sentinel")
        result = run(native, "--print-rpath", "--shrink-rpath", "--allowed-rpath-prefixes", glibc,
                     "--no-clobber-old-sections", "--build-resolution-cache", "--output", output, case, check=False)
        assert result.stdout == (original+"\n").encode() and case.read_bytes() == changed
        if index == cache_spelling:
            assert result.returncode == 1 and result.stderr == b"patchelf: cache section has another owner\n"
            assert output.read_bytes() == b"sentinel"
            try:
                predicted_files(bytes(changed), os.fsencode(glibc))
            except ValueError as error:
                assert str(error) == "expected one named cache section"
            else:
                raise AssertionError("forecast admitted competing named owners")
        else:
            assert result.returncode == 0 and not result.stderr
            _, predicted = predicted_files(bytes(changed), os.fsencode(glibc))
            assert output.read_bytes() == predicted
            assert observe(output, system)["pixel"] == "112233ff"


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
exec(compile(source+"    publications()\n    mixed_architecture()\n    check_predictions()\n    check_name_election()\n", str(prep), "exec"), globals())
