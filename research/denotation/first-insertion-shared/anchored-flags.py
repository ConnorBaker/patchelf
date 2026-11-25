"""Check the public first-FLAGS word equation at the one base allowed by a fixed DEBUG."""
import json
import runpy
import struct
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
interaction = runpy.run_path(str(here / "interaction.py"))
h = interaction["helpers"]
geom = runpy.run_path(str(here.parents[1] / "compact-editor/active-table-source/lld-startup/geometry.py"))
lean = """import Editor.Dynamic
open Editor.Dynamic
def main (argv : List String) : IO Unit := do
  let [src, out] := argv | throw (IO.userError "two files required")
  let .ok old := prefixWords (← IO.FS.readBinFile src) | throw (IO.userError "original DYNAMIC")
  let .ok new := prefixWords (← IO.FS.readBinFile out) | throw (IO.userError "moved DYNAMIC")
  unless new == flagWords old do throw (IO.userError "wrong first FLAGS_1 words")
"""


def callbacks(data):
    tags, _, debug, _, _, read = h["s"]["h"]["image"](data)
    assert tags[27] == tags[28] == 8
    return debug, [struct.unpack("<Q", read(tags[t], 8))[0] for t in (26, 25)], tags


def check(fixtures, work):
    moved, editor = h["moved"], h["selected"]
    receipt = json.loads((here / "interaction.json").read_text())
    assert moved.sha(editor) == receipt["editors"]["selected"]
    (work / "Check.lean").write_text(lean)
    lib = h["s"]["ROOT"] / "editor/.lake/build/lib/lean"
    for name in ["vexe", "zlib-first"]:
        src, out = fixtures / name, work / "out"
        assert moved.sha(src) == receipt["subjects"][name]["source"]
        path = h["s"]["path"] if name == "vexe" else moved.REQUESTED
        named, numeric = ["--set-rpath", path], ["--no-default-lib"]
        for first, second in [(named, numeric), (numeric, named)]:
            assert not interaction["invoke"](editor, src, out, first + second)
            assert not interaction["invoke"](editor, src, out, first)
        raw = bytearray(src.read_bytes())
        phoff, shoff, programs, sections = h["directory"](raw)
        (di, dyn), = [(i, p) for i, p in programs if p[0] == 2]
        (si, sec), = [(i, s) for i, s in sections if s[1] == 6]
        debug, original, tags = callbacks(raw)
        assert tags[26] == dyn[3] - 16 and tags[25] == dyn[3] - 8 and h["FLAGS"] not in tags
        dyn[2:7] = [dyn[2]-16, dyn[3]-16, dyn[4]-16, dyn[5]+16, dyn[6]+16]
        sec[3:6] = [dyn[3], dyn[2], dyn[5]]
        geom["PH"].pack_into(raw, phoff + di * geom["PH"].size, *dyn)
        geom["SH"].pack_into(raw, shoff + si * geom["SH"].size, *sec)
        struct.pack_into("<QQ", raw, dyn[2], h["FLAGS"], h["NODEFLIB"])
        out.write_bytes(raw)
        assert h["table"](out)[1] == [(h["FLAGS"], h["NODEFLIB"])] + h["table"](src)[1]
        moved.run(h["s"]["h"]["SDK"] / "lean", "--run", work / "Check.lean", src, out,
                  env=moved.FIXED | {"LEAN_PATH": str(lib)})
        new_debug, result, new_tags = callbacks(out.read_bytes())
        assert new_debug == debug and tags[13] == new_tags[13]
        assert result == [h["FLAGS"], h["NODEFLIB"]] and result[0] != original[0]
        print(name, "debug", debug, "file array [fini, init]", original, "→", result)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-anchored-flags-") as tmp:
        work = Path(tmp)
        fixtures = work / "fixtures"
        fixtures.mkdir()
        h["prepare"](fixtures)
        check(fixtures, work)
