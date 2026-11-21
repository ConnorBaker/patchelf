"""Compare RPATH/RUNPATH occurrence selection in a local, three-provider package."""

import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def compile_c(source, output, *flags):
    subprocess.run(["cc", source, *flags, "-o", output], check=True)


def dynamic(image):
    assert image[:6] == b"\x7fELF\x02\x01"
    shoff, = struct.unpack_from("<Q", image, 40)
    stride, count = struct.unpack_from("<HH", image, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", image, shoff + i * stride)
                for i in range(count)]
    table, = (s for s in sections if s[1] == 6)
    pool_offset = sections[table[6]][4]
    rows = [(pos, *struct.unpack_from("<qQ", image, pos))
            for pos in range(table[4], table[4] + table[5], 16)]
    return rows, pool_offset


def install_both(image, first, last):
    data = bytearray(image)
    rows, pool = dynamic(data)
    pos, _, name = next(row for row in rows if row[1] == 29)
    unused = next(row[0] for row in rows if row[1] == 0)
    assert data[pool + name:pool + name + 21] == b"firstPATH:secondPATH\0"
    data[pool + name + 9] = 0
    struct.pack_into("<qQ", data, pos, first, name)
    struct.pack_into("<qQ", data, unused, last, name + 10)
    return data


def paths(image):
    rows, pool = dynamic(image)
    result = []
    for _, tag, index in rows:
        if tag == 0:
            break
        if tag in (15, 29):
            start = pool + index
            result.append([tag, image[start:image.index(0, start)].decode()])
    return result


def build_package(root):
    provider = root / "answer.c"
    soname = "libpatchelf_role_answer.so"
    for name, code in [("firstPATH", 11), ("secondPATH", 22), ("newpath", 42)]:
        (root / name).mkdir()
        provider.write_text(f"int answer(void) {{ return {code}; }}\n")
        compile_c(provider, root / name / soname, "-shared", "-fPIC", "-Wl,-soname," + soname)
    consumer = root / "fixture.c"
    consumer.write_text("extern int answer(void); int value(void) { return answer(); }\n")
    library = root / "libfixture.so"
    compile_c(consumer, library, "-shared", "-nostdlib", "-fPIC", "-L" + str(root / "firstPATH"),
              "-lpatchelf_role_answer", "-Wl,-soname,libfixture.so", "-Wl,--enable-new-dtags",
              "-Wl,-rpath,firstPATH:secondPATH", "-Wl,--spare-dynamic-tags=4")
    app = root / "app.c"
    app.write_text("extern int value(void); int main(void) { return value(); }\n")
    compile_c(app, root / "app", "-L" + str(root), "-lfixture", "-Wl,--allow-shlib-undefined",
              "-Wl,-rpath,$ORIGIN")
    return library, soname


def lookup(root):
    proc = subprocess.run(["./app"], cwd=root, env={"LC_ALL": "C", "LD_DEBUG": "bindings"},
                          capture_output=True, text=True)
    bindings = [line.split("libfixture.so [0] to ", 1)[1].split(" [0]")[0]
                for line in proc.stderr.splitlines()
                if "libfixture.so [0] to " in line and "answer'" in line]
    return proc.returncode, bindings


def check(root, editors):
    library, soname = build_package(root)
    template = library.read_bytes()
    records = []
    source = root / "source.so"
    for first, last in [(15, 29), (29, 15)]:
        original = install_both(template, first, last)
        source.write_bytes(original)
        library.write_bytes(original)
        before = lookup(root)
        assert before == ((22, ["secondPATH/" + soname]) if first == 15 else (11, ["firstPATH/" + soname]))
        for force in [False, True]:
            expected = "secondPATH" if force and first == 29 else "newpath"
            for revision, editor in editors.items():
                command = [editor, *(["--force-rpath"] if force else []), "--set-rpath", "newpath",
                           "--output", library, source]
                subprocess.run(command, check=True, capture_output=True)
                printed = subprocess.check_output([editor, "--print-rpath", library], text=True).strip()
                observed = paths(library.read_bytes())
                expected_rows = [[first, "firstPATH"], [last, "secondPATH"]]
                expected_rows[0 if first == 29 else 1] = [15 if force else 29, "newpath"]
                assert observed == expected_rows
                after = lookup(root)
                assert after == (22 if expected == "secondPATH" else 42, [expected + "/" + soname])
                assert source.read_bytes() == original and printed == expected
                chosen = root / expected / soname
                chosen.rename(root / "withdrawn")
                assert lookup(root) == (127, [])
                (root / "withdrawn").rename(chosen)
                records.append(dict(revision=revision, force=force, original=paths(original),
                                    resulting=observed, printed=printed,
                                    sourceLookup=before, editedLookup=after, withdrawnExit=127))
    return records


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("Usage: replay.py UPSTREAM_2b4b49d3 SELECTED_0b94babb CANDIDATE_0834265e")
    editors = dict(zip(["2b4b49d3", "0b94babb", "0834265e"], map(os.path.abspath, sys.argv[1:])))
    hashes = {}
    for name, path in editors.items():
        with open(path, "rb") as stream:
            hashes[name] = hashlib.file_digest(stream, "sha256").hexdigest()
    with tempfile.TemporaryDirectory() as root:
        print(json.dumps(dict(editors=hashes, platform=os.uname().machine,
                              libc=os.confstr("CS_GNU_LIBC_VERSION"), runs=check(Path(root), editors)), indent=2))
