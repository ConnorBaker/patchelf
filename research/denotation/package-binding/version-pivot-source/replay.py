"""Check the source implication against the frozen editor and, optionally, its ordinary native."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EDITOR = ROOT / "editor"
BASE = "cea3ba766"
INPUTS = ["editor/Editor/Dynamic.lean", "editor/proofs/FileRealization.lean", "editor/proofs/WheelStage.lean"]


def originals(work):
    case = runpy.run_path(str(HERE.parent / "version-index.py"))
    data, tags = case["prepare"](work)
    pointer = tags[0x6ffffff0] + 8
    for width in (9, 10):
        raw = bytearray(data)
        struct.pack_into("<II6Q", raw, 64 + 4 * 56, 1, 6, 0xfe8c, 0x3fe8c, 0x3fe8c, width, 16, 65536)
        struct.pack_into("<Q", raw, pointer, 0x3fe8c)
        (work / str(width)).write_bytes(raw)
    sht = case["get"](data, 40)
    symbol = case["get"](data, sht + 17 * 64 + 24) + 17 * 24
    for delta in (-1, 0):
        raw = bytearray(data)
        struct.pack_into("<BBHQQ", raw, symbol + 4, 1, 0, 0xfff1, 0x10000 + pointer + delta, 1)
        (work / f"pointer{delta}").write_bytes(raw)

    startup = runpy.run_path(str(HERE.parent / "startup-version.py"))
    lost = startup["source"](data, True)
    for name, raw in [("lost", lost), ("gained", startup["gained"](data)),
                      ("neighbor", startup["source"](data, False)), ("separate", startup["separate"](lost))]:
        (work / name).write_bytes(raw)


def startup_reads(work, phase):
    guest = HERE.parent / "startup-version.py"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    if phase:
        exchange = runpy.run_path(str(guest))["exchange_labels"]
        for name in ("pointer0", "lost", "gained"):
            assert exchange((work / name).read_bytes()) == (work / (name+".public")).read_bytes()
        direct = bytearray((work / "separate").read_bytes())
        row = struct.unpack_from("<Q", direct, 64+2*56+8)[0]
        assert struct.unpack_from("<Q", direct, row)[0] == 15 and direct.count(b"$ORIGIN/old\0") == 1
        struct.pack_into("<Q", direct, row, 29)
        assert direct.replace(b"$ORIGIN/old\0", b"$ORIGIN/new\0") == (work / "separate.public").read_bytes()
    for case, before, after in [("lost", (4,4,99,35), (4,15,61,35)), ("gained", (15,15,61,35), (15,4,99,35)),
                                ("neighbor", (15,15,61,35), (15,15,61,35)), ("separate", (4,4,99,35), (4,4,99,35))]:
        if phase:
            after = {"lost": (4,4,99,35), "gained": (29,29,61,35)}.get(case, after)
        for name, expected in [(case, before), (case+".public", after)]:
            file = work / name
            raw = file.read_bytes()
            dyn = struct.unpack_from("<Q", raw, 64+2*56+8)[0]
            ptr = struct.unpack_from("<Q", raw, dyn+14*16+8)[0]
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                words = sp.check_output([sys.executable, "-B", guest, "guest", file, str(mode), str(0x1fe8c), str(ptr)], env=env)
                assert tuple(map(int, words.split())) == expected, (name, mode, words, expected)
        print(case, before, after, hashlib.sha256((work / (case+".public")).read_bytes()).hexdigest())


def run(work, args):
    def patch(file):
        sp.run(["patch", "--quiet", "-p1", "-i", file], cwd=work, check=True)
    phase = args.startup or args.frame
    flavor = "frame" if args.frame else ("startup" if phase else ("slices" if args.slices else "pointwise"))
    for source in INPUTS:
        target = work / source
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(sp.check_output(["git", "show", f"{BASE}:{source}"], cwd=ROOT))
    patch(HERE.parent / f"version-retag-{flavor}.patch")
    if args.frame in ("values", "roster", "relr"):
        patch(HERE.parent / "version-retag-frame-values.patch")
    if args.frame == "relr":
        patch(HERE.parent / "version-retag-frame-relr.patch")
    patch(HERE / "from-choice.patch")
    for module in ("Pivot.lean", "PivotFile.lean", "Check.lean"):
        shutil.copyfile(HERE / module, work / module)
    if args.slices or phase:
        patch(HERE / "slices.patch")
    if phase:
        patch(HERE / "startup.patch")
    if args.frame:
        patch(HERE / "frame-pivot.patch")
        patch(HERE / "wheel-authorize.patch")
        for module in ("StableForced.lean", "Forced.lean", "ForcedCheck.lean"):
            shutil.copyfile(HERE / module, work / module)
    if args.frame == "roster":
        sp.run(["git", "apply", "--include=editor/Editor/Dynamic.lean",
                HERE.parent / "version-retag-frame-roster.patch"], cwd=work, check=True)
        patch(HERE / "roster-source.patch")
    if args.issued:
        if args.frame not in ("values", "roster", "relr"):
            raise ValueError("--issued requires --frame-values, --frame-roster or --frame-relr")
        patch(HERE / "issued-source.patch")
        for module in ("Issued", "NoteInput"):
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
    lib = EDITOR / ".lake/build/lib/lean"
    editor = work / "Editor"
    editor.mkdir()
    for file in (lib / "Editor").iterdir():
        if file.is_dir() or (file.suffix == ".olean" and file.name != "Dynamic.olean"):
            (editor / file.name).symlink_to(file)
    env = {**os.environ, "VERSION_PIVOT_INPUTS": str(work), "LEAN_PATH": os.pathsep.join(map(str, [
        work, EDITOR / "proofs/.lake/build/lib/lean", lib,
        EDITOR / "proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    env["VERSION_PIVOT_STARTUP"] = str(int(bool(phase)))
    if args.native:
        expected = {"pointwise": "174a936c920a4a872749083169d8e5decbbd63367a623ad3d31ac0bd495c918c",
                    "roster": "d39f0a31b4fa6a83dccf197ea030a52d87b70a656380501299562a9ae80edd65",
                    "relr": "794752bef91cd0c1d7c7e4c1fa0452a46362d2c30882d075c4619e892b26c9d6",
                    "values": "550d1f08759a905d9a66d2631b28ca7504aadd513353130ce78fa2b02ed3d89d",
                    "frame": "a265e756bd864d1295d4e60ed9610cae990d1e1b75694c75b63c8601daf2f6fe",
                    "startup": "5c857eabb3a73acd69518065a613e680ff63fde1bdb16a84a50d03d3b34cd178",
                    "slices": "80370643f343fe6f34192f77364bcf9bdd894026f04d1154f6181a1ebd94a142"}
        assert hashlib.sha256(args.native.read_bytes()).hexdigest() == expected[args.frame or flavor]
        env["VERSION_PIVOT_EDITOR"] = str(args.native.resolve())
    def lean(*opts):
        sp.run(["lean", "-DwarningAsError=true", *opts], cwd=work, env=env, check=True)
    if args.facet:
        shutil.copyfile(args.facet, editor / "Dynamic.olean")
    else:
        shutil.copyfile(work / INPUTS[0], editor / "Dynamic.lean")
        lean("-o", "Editor/Dynamic.olean", "Editor/Dynamic.lean")
    shutil.copyfile(work / INPUTS[1], work / "FileRealization.lean")
    mods = ["FileRealization", "Pivot", "PivotFile"]
    if args.issued:
        mods.extend(["Issued", "NoteInput"])
    if args.frame == "roster":
        mods.append("RosterFrame")
    if args.frame:
        shutil.copyfile(work / INPUTS[2], work / "WheelStage.lean")
        mods.extend(["WheelStage", "StableForced", "Forced"])
    for mod in mods:
        lean("-o", f"{mod}.olean", f"{mod}.lean")
    originals(work)
    lean("Check.lean")
    startup_reads(work, phase)
    kernel_root = "PivotFile"
    if args.frame:
        sp.run(["bash", HERE.parent / "stable-version-inputs.sh", "--prepare", work / "pair"], cwd=ROOT, check=True)
        if args.issued:
            cases = work / "marked"
            sp.run([sys.executable, "-B", HERE.parent / "version-marked-inputs.py", "--prepare", cases],
                   cwd=ROOT, check=True)
            env["VERSION_MOVED_POOL_CASES"] = str(cases)
        lean("-o", "ForcedCheck.olean", "ForcedCheck.lean")
        if args.frame == "roster":
            lean("RosterFault.lean")
        kernel_root = "ForcedCheck"
    if args.kernel:
        sp.run(["leanchecker", "--fresh", kernel_root], cwd=work, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true", help="fresh kernel audit of the full file theorem")
    flavor = parser.add_mutually_exclusive_group()
    flavor.add_argument("--slices", action="store_true")
    flavor.add_argument("--startup", action="store_true", help="bounded startup version semantics and fixed-size pivot theorem")
    flavor.add_argument("--frame", action="store_const", const="frame", help="version-frame source laws for the pivot, forced ADD, and forced SET")
    flavor.add_argument("--frame-values", dest="frame", action="store_const", const="values", help="preserve fully read non-path names through a relocated string pool")
    flavor.add_argument("--frame-relr", dest="frame", action="store_const", const="relr", help="trace packed stores in the binding frame")
    flavor.add_argument("--frame-roster", dest="frame", action="store_const", const="roster",
                        help="share the original and fresh name acquisitions and retain their positive source proofs")
    parser.add_argument("--issued", action="store_true", help="derive the two cache drops and subsequent path assignments from their originals")
    parser.add_argument("--native", type=Path, help="ordinary frozen executable, independently checked byte for byte")
    parser.add_argument("--facet", type=Path, help="optional prebuilt Dynamic.olean from the exact chosen frozen patch")
    with tempfile.TemporaryDirectory(prefix="elf-pivot-source-") as temp:
        run(Path(temp), parser.parse_args())
