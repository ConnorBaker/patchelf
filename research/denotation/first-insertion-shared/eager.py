"""Test whether ordinary and PLT relocations can share a phase on the two full AArch64 originals."""

import argparse
import re
import runpy
import shutil
import struct
import tempfile
from pathlib import Path

h = runpy.run_path(str(Path(__file__).with_name("interaction.py")))
helpers, moved = h["helpers"], h["moved"]


DT_PLTRELSZ, DT_STRTAB = 2, 5
DT_RELA, DT_RELASZ, DT_RELAENT, DT_STRSZ = 7, 8, 9, 10
DT_RPATH, DT_PLTREL, DT_DEBUG, DT_JMPREL, DT_RUNPATH = 15, 20, 21, 23, 29


def coalesce(source, output, request):
    """Construct the comparison on the two ELF64 little-endian RELA fixtures."""
    data = bytearray(source.read_bytes())
    phoff, shoff, programs, sections = helpers["directory"](data)
    dynamic, rows = helpers["table"](source)
    assert request and "\0" not in request
    tags = dict(rows)
    assert all(
        sum(tag == t for t, _ in rows) == 1
        for tag in (
            DT_PLTRELSZ,
            DT_STRTAB,
            DT_RELA,
            DT_RELASZ,
            DT_RELAENT,
            DT_STRSZ,
            DT_PLTREL,
            DT_DEBUG,
            DT_JMPREL,
        )
    )
    assert not {DT_RPATH, DT_RUNPATH, helpers["FLAGS"]}.intersection(tags)
    assert tags[DT_RELA] + tags[DT_RELASZ] == tags[DT_JMPREL]
    assert tags[DT_PLTREL] == DT_RELA and tags[DT_RELAENT] == 24
    i, load = next((i, p) for i, p in programs if p[0] == 1 and p[2] == 0)
    j, pool = next((j, s) for j, s in sections if s[1] == 3 and s[3] == tags[DT_STRTAB])
    assert load[1] == 4 and load[5] == load[6] and pool[5] == tags[DT_STRSZ] and pool[8] == 1
    at = len(data)
    extended = data[pool[4] : pool[4] + pool[5]] + request.encode() + b"\0"
    data.extend(extended)
    assert all(load[3] + len(data) <= p[3] for k, p in programs if k != i and p[0] == 1)
    struct.pack_into("<QQ", data, phoff + 56 * i + 32, len(data), len(data))
    struct.pack_into("<QQQ", data, shoff + 64 * j + 16, load[3] + at, at, len(extended))
    changes = {
        DT_STRTAB: (DT_STRTAB, load[3] + at),
        DT_STRSZ: (DT_STRSZ, len(extended)),
        DT_RELASZ: (DT_RELASZ, tags[DT_RELASZ] + tags[DT_PLTRELSZ]),
        DT_JMPREL: (DT_RUNPATH, tags[DT_STRSZ]),
        DT_PLTRELSZ: (helpers["FLAGS"], helpers["NODEFLIB"]),
    }
    result = [changes.get(tag, (tag, val)) for tag, val in rows if tag != DT_PLTREL]
    assert result.index((DT_DEBUG, 0)) == rows.index((DT_DEBUG, 0))
    encoded = b"".join(struct.pack("<QQ", *r) for r in result)
    data[dynamic[2] : dynamic[2] + dynamic[5]] = encoded.ljust(dynamic[5], b"\0")
    output.write_bytes(data)
    output.chmod(0o755)


def watch(file, slot, environment, immediate):
    commands = ["set disable-randomization off", "set environment LD_LIBRARY_PATH " + environment]
    if immediate:
        commands.append("set environment LD_BIND_NOW 1")
    read = (
        f'p=int(gdb.parse_and_eval("*(unsigned long *){slot}")); '
        'print("slot-owner",gdb.solib_name(p) or "executable")'
    )
    commands += ["start", "python " + read, "break uncompress2", "continue", "python " + read]
    result = moved.run(
        "gdb",
        "-nx",
        "-batch",
        "-iex",
        "set debuginfod enabled off",
        *(w for cmd in commands for w in ("-ex", cmd)),
        "--args",
        file,
        env=moved.FIXED,
    )
    return [Path(d).name for d in re.findall("^slot-owner (.*)$", result.stdout.decode(), re.MULTILINE)]


def check(fixtures, work):
    install = work / "moved"
    shutil.copytree(fixtures / "installed", install, ignore=shutil.ignore_patterns("bin"))
    (install / "bin").mkdir()
    env = str(install / "lib") + ":" + helpers["libdir"]
    environment = moved.FIXED | {"LD_LIBRARY_PATH": env}
    for name in ["vexe", "zlib-first"]:
        original = fixtures / name
        request = helpers["s"]["path"] if name == "vexe" else moved.REQUESTED
        out = install / "bin" / name
        coalesce(original, out, request)
        seen = h["observe"](fixtures, original, out, request, True, True)
        assert seen["original_debug_slot_live"] == 1 and seen["legacy_fini"]
        old, new = [
            helpers["joint"]["observations"](fixtures, original, f, environment) for f in [original, out]
        ]
        for field in [
            "debug",
            "fixed_init",
            "fixed_fini",
            "active_init",
            "active_fini",
            "file_fini_dispatch",
        ]:
            assert old[field] == new[field]
        print(name, moved.sha(original), moved.sha(out), seen["with_dependencies"].strip())
    original = fixtures / "zlib-first"
    out = install / "bin/zlib-first"
    rel = moved.run("readelf", "-Wr", original).stdout.decode()
    slot = int(re.search(r"^([0-9a-f]+).*JUMP_SLOT\s+.*\buncompress2@", rel, re.MULTILINE)[1], 16)
    for f, now, first in [
        (original, False, "executable"),
        (original, True, "libPz.so"),
        (out, False, "libPz.so"),
        (out, True, "libPz.so"),
    ]:
        assert watch(f, slot, env, now) == [first, "libPz.so"]
    optional = install / "bin/optional"
    data = bytearray(original.read_bytes())
    _, _, _, ss = helpers["directory"](data)
    (pool,) = [s for _, s in ss if s[1] == 3 and s[3] == dict(helpers["table"](original)[1])[DT_STRTAB]]
    start = data.index(b"abort\0", pool[4], pool[4] + pool[5])
    data[start : start + 5] = b"absnt"
    optional.write_bytes(data)
    optional.chmod(0o755)
    eager, ordinary = [install / "bin" / n for n in ["optional-eager", "optional-upstream"]]
    coalesce(optional, eager, moved.REQUESTED)
    assert h["invoke"](
        fixtures / "upstream", optional, ordinary, ["--set-rpath", moved.REQUESTED, "--no-default-lib"]
    )
    for program, now, success in [
        (optional, False, True),
        (ordinary, False, True),
        (optional, True, False),
        (ordinary, True, False),
        (eager, False, False),
    ]:
        proc = moved.run(program, env=environment | ({"LD_BIND_NOW": "1"} if now else {}), check=False)
        if success:
            assert proc.returncode == 0 and proc.stdout == b"42 1.3.2 relocated package\n"
        else:
            assert proc.returncode == 127 and b"undefined symbol: absnt" in proc.stderr
    print("uncompress2 slot", hex(slot), "optional import", moved.sha(optional), moved.sha(eager))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-binding-") as scratch:
        work = Path(scratch)
        fixtures = args.fixtures
        if fixtures is None:
            fixtures = work / "fixtures"
            fixtures.mkdir()
            helpers["prepare"](fixtures)
        check(fixtures, work)
