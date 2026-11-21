"""Compare two SETs on byte-identical packages except for one RUNPATH index."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay import compile_c, dynamic, lookup, paths


def make_package(root, earlier_hidden):
    soname = "libdemo.so"
    provider = root / "provider.c"
    for directory, result in [(soname, 22), ("old", 11), ("x", 42)]:
        (root / directory).mkdir()
        provider.write_text(f"int answer(void) {{ return {result}; }}\n")
        compile_c(provider, root / directory / soname, "-shared", "-fPIC", "-nostdlib",
                  "-Wl,-soname," + soname)
    consumer = root / "consumer.c"
    consumer.write_text("extern int answer(void); int value(void) { return answer(); }\n")
    library = root / "libfixture.so"
    reserve = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    compile_c(consumer, library, "-shared", "-fPIC", "-nostdlib", "-L" + str(root / soname),
              "-ldemo", "-Wl,-soname,libfixture.so", "-Wl,-rpath," + reserve,
              "-Wl,--enable-new-dtags", "-Wl,--spare-dynamic-tags=4")
    app = root / "app.c"
    app.write_text("extern int value(void); int main(void) { return value(); }\n")
    compile_c(app, root / "app", "-L" + str(root), "-lfixture", "-Wl,--allow-shlib-undefined",
              "-Wl,-rpath,$ORIGIN")
    buf = bytearray(library.read_bytes())
    rows, pool = dynamic(buf)
    path_pos, _, offset = next(r for r in rows if r[1] == 29)
    _, _, dep = next(r for r in rows if r[1] == 1)
    assert buf[pool+dep:pool+dep+11] == b"libdemo.so\0"
    assert buf[pool+offset:pool+offset+len(reserve)+1] == reserve.encode() + b"\0"
    buf[pool+offset:pool+offset+15] = b"libdemo.so\0old\0"
    spare = next(pos for pos, tag, _ in rows if tag == 0)
    struct.pack_into("<qQ", buf, spare, 15, offset + 11)
    if earlier_hidden:
        # The final RUNPATH has separate storage and one reference in both inputs.
        # A forced same-text edit exposes the earlier RUNPATH without changing its bytes.
        buf[pool+offset+15:pool+offset+19] = b"old\0"
        final_pos = next(pos for pos, tag, _ in rows if tag == 0 and pos > spare)
        struct.pack_into("<qQ", buf, final_pos, 29, offset + 15)
    shared = bytearray(buf)
    struct.pack_into("<qQ", shared, path_pos, 29, dep)
    return library, {"separate": buf, "shared": shared}


def selected_references(image):
    """Count first-NUL aliases on this unversioned ELF64 fixture."""
    rows, pool = dynamic(image)
    active_rows = []
    for _, tag, index in rows:
        if tag == 0:
            break
        active_rows.append((tag, index))
    paths_by_kind = {tag: index for tag, index in active_rows if tag in (15, 29)}
    index = paths_by_kind[29] if 29 in paths_by_kind else paths_by_kind[15]
    end = image.index(0, pool + index)
    refs = [idx for _, tag, idx in rows if tag in (1, 14, 15, 29)]
    section_offset, = struct.unpack_from("<Q", image, 40)
    stride, count = struct.unpack_from("<HH", image, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", image, section_offset + i * stride)
                for i in range(count)]
    assert all(section[1] not in (0x6ffffffd, 0x6ffffffe) for section in sections)
    symbols, = (section for section in sections if section[1] == 11)
    assert sections[symbols[6]][4] == pool
    refs.extend(struct.unpack_from("<I", image, pos)[0]
                for pos in range(symbols[4], symbols[4] + symbols[5], symbols[9]))
    return sum(image.index(0, pool + idx) == end for idx in refs)


def observe(editor, root, library):
    printed = subprocess.check_output([editor, "--print-rpath", library]).rstrip(b"\n").decode()
    rc, providers = lookup(root)
    image = library.read_bytes()
    return {"paths": paths(image), "print": printed, "exit": rc, "binding": providers,
            "selected_references": selected_references(image)}


def run(editor, earlier_hidden):
    editor = Path(editor).resolve()
    with TemporaryDirectory() as directory:
        root = Path(directory)
        library, sources = make_package(root, earlier_hidden)
        result = {}
        for kind, source in sources.items():
            library.write_bytes(source)
            trace = [observe(editor, root, library)]
            commands = [["--set-rpath", "x"], ["--force-rpath", "--set-rpath", "x"]]
            if earlier_hidden:
                commands.insert(0, ["--force-rpath", "--set-rpath", "old"])
            for flags in commands:
                proc = subprocess.run([editor, *flags, library], capture_output=True)
                if proc.returncode:
                    trace.append({"refusal": proc.returncode, "stderr": proc.stderr.decode()})
                    break
                trace.append(observe(editor, root, library))
            result[kind] = trace
        return {"editor": hashlib.sha256(editor.read_bytes()).hexdigest(), "cases": result}


if __name__ == "__main__":
    results = {mode: [run(editor, hidden) for editor in sys.argv[1:]]
               for mode, hidden in [("active", False), ("earlier", True)]}
    for mode, runs in results.items():
        reference = runs[0]
        assert reference["editor"] == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
        cases = reference["cases"]
        fields = ["paths", "print", "exit", "binding"]
        assert all(cases["separate"][0][k] == cases["shared"][0][k] for k in fields)
        counts = [cases[kind][0]["selected_references"] for kind in ["separate", "shared"]]
        assert counts == ([1, 2] if mode == "active" else [1, 1])
        for kind, final in [("separate", 11), ("shared", 42)]:
            expected = [22, 42, final] if mode == "active" else [11, 22, 42, final]
            assert [s["exit"] for s in cases[kind]] == expected
            assert all(len(s["binding"]) == 1 for s in cases[kind])
    print(json.dumps(results, indent=2))
