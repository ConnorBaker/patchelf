"""Recreate the source variants and check the ordinary relocation consumers on real ELF files."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "6d3b79a8a"
MODULE = Path("theory/ElfTheory/RelocationTargets.lean")
JUNCTION = HERE.parents[1] / "armhf-interpreter-prefix/joint-placement"
VARIANTS = {
    "source": "d36c7811188a0e7987209a15f12cf8ad68bcf7e5cac3498dec39be4e76b6666f",
    "mode": "64a66bb0bc1cdc53ace3ca08767ced1e78ce7032876e851cd4a001117e729068",
    "section": "5b7f14c6660f29ee4c0d059a70a5d7bf2d6089da70d0daf4d51dab32c1c12f5a",
    "recognized": "80ea4abb336d29857bbdab9dc2ca90c90d4766b60f65895ec3f59af2a8191bce",
    "initial": "6f032b8ad748295068c35f0ce8fa2ac1518346b4928b6b1e2d3f0f0329bf44fe",
}


def baseline(path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{BASE}:{path}"])


def prepare(work, variant):
    # Isolate the program sources and reuse the built editor dependency.
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()):
        raise ValueError("prepare needs an empty destination")
    project = work / "theory"
    project.mkdir()
    for src in (ROOT / "theory").iterdir():
        if src.is_file() and (src.suffix in (".lean", ".json", ".toml") or src.name == "lean-toolchain"):
            shutil.copy2(src, project / src.name)
    shutil.copytree(ROOT / "theory/ElfTheory", project / "ElfTheory")
    (work / "editor").symlink_to(ROOT / "editor", target_is_directory=True)
    path = work / MODULE
    path.write_bytes(baseline(MODULE))
    change = "startup-one-byte.patch" if variant == "initial" else "startup-bindings.patch"
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / change], cwd=work, check=True)
    if variant in ("mode", "section", "recognized"):
        s = path.read_text().replace("import ElfTheory.LinkedOwners\n", "")
        s = s.replace("(ps : Array Entry) (target : Nat)", "(ps ss : Array Entry) (target : Nat)")
        s = s.replace("  let ss ← LinkedOwners.entriesAt (← fetch ⟨0,f.headerSize⟩) size false\n", "")
        s = s.replace("(dyn : Entry)", "(dyn : Entry) (ss : Array Entry := #[])")
        s = s.replace("executable f fileSize ps old", "executable f fileSize ps ss old")
        s = s.replace("ps rows dyn).run", "ps rows dyn ss).run")
        if variant in ("section", "recognized"):
            a = s.index("  -- Ordinary glibc, with profiling")
            b = s.index("    let got ← one 3", a)
            s = s[:a] + "  if !(vals 23).isEmpty then\n" + s[b:]
            s = s.replace("(!f.wide || k == glob)", "k == glob").replace("(mayLazy && ptr != main)", "ptr != main")
        if variant == "recognized":
            s = s.replace("  return s.file", """  let code := s.file.pos+(target-s.va)
  require (target+10 ≤ s.va+s.file.len)
  require ((← field f code 1) == 0x68 && (← field f (code+5) 1) == 0xe9) -- PUSH imm32 then JMP rel32.
  return s.file""")
        path.write_text(s)
        removal = MODULE.with_name("Removal.lean")
        before = baseline(removal).decode()
        (work / removal).write_text(before.replace("RelocationTargets.protect? src g.f g.machine g.programs old g.runtime",
            "RelocationTargets.protect? src g.f g.machine g.programs old g.runtime g.sections"))
    assert sha256(path.read_bytes()).hexdigest() == VARIANTS[variant]
    old = baseline(MODULE).decode().replace("ElfTheory.RelocationTargets", "ElfTheory.Legacy")
    (work / "Legacy.lean").write_text(old)
    print(variant, VARIANTS[variant])


def invoke(tool, args, source, destination):
    destination.write_bytes(b"prior output")
    p = subprocess.run([tool, *args, "--output", destination, source], capture_output=True)
    return p.returncode, p.stdout, destination.read_bytes()


def check(tool, selected, early, work):
    tools = [selected, tool]
    wire = runpy.run_path(str(JUNCTION / "i386-startup.py"))
    src = wire["FIXTURES"] / "no-rpath-i386"
    e = wire["Elf"](src.read_bytes())
    _, dynamic = e.program(2)
    _, plt = e.section(b".rel.plt")
    dest = struct.unpack_from("<I", e.data, plt[4])[0]
    rows = [(i, *struct.unpack_from("<II", e.data, i)) for i in range(dynamic[1], dynamic[1]+dynamic[4], 8)]
    stop = next(i for i, t, _ in rows if not t)
    assert stop + 16 < dynamic[1]+dynamic[4]
    for name, fields, succeeds in [
            ("no tag", [], False), ("old NOW", [(24,0)], True), ("flags", [(30,8)], True),
            ("flags-1", [(0x6ffffffb,1)], True), ("other flags", [(0x6ffffffb,2)], False),
            ("last NOW", [(30,0),(30,8)], True), ("last lazy", [(30,8),(30,0)], False)]:
        data = bytearray(e.data)
        struct.pack_into("<I", data, e.affine(dest,4), 0)
        for j, pair in enumerate(fields):
            struct.pack_into("<II", data, stop+8*j, *pair)
        source, out = work / "i386", work / "edited"
        source.write_bytes(data)
        status, _, payload = invoke(tool, ["--set-rpath", "$ORIGIN/providers"], source, out)
        assert status == (0 if succeeds else 1), name
        if succeeds:
            assert wire["run"](tool,"--print-rpath","--print-needed",out)[0] == b"$ORIGIN/providers\nlibc.so.6\n"
            # SET retains the original physical slot even when the eager loader overwrites it.
            assert struct.unpack_from("<I", payload, e.affine(dest,4))[0] == 0
        else:
            assert payload == b"prior output"
        print(name, status)
    host = work / "host"
    host.mkdir()
    existing = runpy.run_path(str(HERE / "relocation-symbol.py"))
    fixture = existing["fixture"]
    raw = fixture.package(host)
    existing["declared_extent"](host, raw, tool, shutil.which("lake"))
    # 64-bit storage with e_machine=EM_386 exercises PoolUses' separate globTag call.
    wrong = bytearray((host / "one.so").read_bytes())
    struct.pack_into("<H", wrong, 18, 3)
    sections = fixture.sections(wrong, fixture.READERS["rows"](wrong)[1])
    for label in (b".rela.dyn", b".rela.plt"):
        row = sections[label][2]
        for i in range(row[4]+8,row[4]+row[5],row[9]):
            kind = struct.unpack_from("<I", wrong, i)[0]
            struct.pack_into("<I", wrong, i, {1025:6,1026:7,1027:8}.get(kind,kind))
    source, out = host / "wrong-machine", host / "out"
    source.write_bytes(wrong)
    for args, expected in [(["--replace-needed","libchoice.so","B"],0),
                           (["--set-rpath","B"],1),(["--print-needed"],0)]:
        a, b = [invoke(t, args, source, out) for t in tools]
        assert a == b and b[0] == expected, args
        if early and args[0] == "--replace-needed":
            assert invoke(early, args, source, out) == (1, b"", b"prior output")
        print("ELF64 EM_386", args[0], b[0], len(b[2]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    p = commands.add_parser("prepare")
    p.add_argument("variant", choices=VARIANTS)
    p.add_argument("work", type=Path)
    c = commands.add_parser("check")
    c.add_argument("trial", type=Path)
    c.add_argument("selected", type=Path)
    c.add_argument("--initial", type=Path)
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.work.resolve(), args.variant)
    else:
        with TemporaryDirectory(prefix="elf-binding-modes-") as d:
            check(args.trial.resolve(), args.selected.resolve(), args.initial and args.initial.resolve(), Path(d))
