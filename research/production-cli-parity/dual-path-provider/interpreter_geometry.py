"""Compare two ordinary commands on the same ELF64 LE AArch64 section declarations."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from replay import compile_c, dynamic, paths
from retag_section_names import sections

LOADER = "/lib/ld-linux-aarch64.so.1"
ORIGINAL_LOADER = "/lib/./ld-linux-aarch64.so.1"


def observations(image):
    _, _, _, rows, _, names = sections(image)
    def bounds(name):
        start, length = rows[names.index(name)][4:6]
        return start, start + length
    start, end = bounds(b".interp")
    interpreter = image[start:end].split(b"\0", 1)[0].decode()
    d0, d1 = bounds(b".dynamic")
    c0, c1 = bounds(b".comment")
    return {"interpreter": interpreter, "paths": paths(image),
            "shared_bytes": max(0, min(d1, c1) - max(d0, c0))}


def check(root, image, editors):
    base, stride, _, rows, _, names = sections(image)
    d, n = rows[names.index(b".dynamic")][4:6]
    slots, _ = dynamic(image)
    stop = next(pos for pos, tag, _ in slots if tag == 0)
    assert d < stop + 16 < d + n - 1
    results = {}
    for editor in editors:
        records = {}
        for case, length in [("ordinary", None), ("empty", 0), ("occupied", 1)]:
            data = bytearray(image)
            if length is not None:
                struct.pack_into("<QQ", data, base + stride * names.index(b".comment") + 24, d+n-1, length)
            source = root / "source"; source.write_bytes(data); source.chmod(0o755)
            initial = observations(data)
            assert initial["interpreter"] == ORIGINAL_LOADER and initial["paths"] == [[29, "$ORIGIN"]]
            assert subprocess.run([source]).returncode == 42
            for action, args in [("interpreter", ["--set-interpreter", LOADER]),
                                 ("equal_width_interpreter", ["--set-interpreter", "/lib///ld-linux-aarch64.so.1"]),
                                 ("retag", ["--force-rpath", "--set-rpath", "$ORIGIN"])]:
                out = root / "result"
                out.write_bytes(b"unpublished")
                run = subprocess.run([editor, *args, "--output", out, source], capture_output=True)
                result = {"status": run.returncode, "error": run.stderr.decode().strip(),
                          "original_shared_bytes": initial["shared_bytes"]}
                if run.returncode:
                    assert out.read_bytes() == b"unpublished"
                else:
                    new = observations(out.read_bytes())
                    assert new["interpreter"] == (ORIGINAL_LOADER if action == "retag" else args[-1])
                    assert new["paths"] == ([[15, "$ORIGIN"]] if action == "retag" else initial["paths"])
                    out.chmod(0o755)
                    result.update(new, guest_exit=subprocess.run([out]).returncode)
                    assert result["guest_exit"] == 42
                assert source.read_bytes() == data
                records[f"{case}/{action}"] = result
        results[hashlib.sha256(editor.read_bytes()).hexdigest()] = records
    return dict(source_sha256=hashlib.sha256(image).hexdigest(), declared_dynamic=n,
                through_first_null=stop+16-d, results=results)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / "app.c"
        source.write_text("int main(void) { return 42; }\n")
        binary = root / "app"
        compile_c(source, binary, "-Wl,--dynamic-linker,"+ORIGINAL_LOADER, "-Wl,-rpath,$ORIGIN",
                  "-Wl,--enable-new-dtags", "-Wl,--spare-dynamic-tags=5")
        print(json.dumps(check(root, binary.read_bytes(), [Path(p).resolve() for p in sys.argv[1:]]), indent=2))
