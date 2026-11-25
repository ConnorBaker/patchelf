"""Replay one ordinary stored-array operation on both public command schedules."""
import json
import os
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
paired = runpy.run_path(str(HERE.parent / "paired-callbacks.py"))
joint, h, moved = (paired[k] for k in ("joint", "helpers", "moved"))
sys.path.insert(0, str(HERE.parent / "construction"))
cost = runpy.run_path(str(HERE.parent / "construction/replay.py"))["cost"]


def symbol_members(file):
    raw = file.read_bytes()
    sections = h["directory"](raw)[3]
    index, = [i for i,s in sections if s[1] == 14]
    text = moved.run("readelf", "-sW", file).stdout.decode()
    symbols = {}
    read = h["s"]["h"]["image"](raw)[-1]
    for line in text.splitlines():
        fields = line.split()
        if len(fields) == 8 and fields[6] == str(index):
            assert fields[4] == "LOCAL"
            address = int(fields[1], 16)
            symbols[fields[7]] = (address, struct.unpack("<Q", read(address, 8))[0])
    assert set(symbols) == {"$d", "__frame_dummy_init_array_entry"}
    return symbols


def scheduled(work, fixtures, exe, src):
    path = h["s"]["path"] if src.name == "vexe" else moved.REQUESTED
    oracle = paired["trial"](work, fixtures, exe, src, False)
    first, out = (work / "relocated/bin" / n for n in ("first", "published"))
    named, numeric = ["--set-rpath", path], ["--no-default-lib"]
    env = moved.FIXED | {"LD_LIBRARY_PATH": h["libdir"]}
    tags = h["s"]["h"]["image"](src.read_bytes())[0]
    symbols = symbol_members(src)
    results = {}
    for label, steps in [("combined", [named + numeric]), ("reverse_argv", [numeric + named]),
                         ("path_first", [named, numeric]), ("flags_first", [numeric, named])]:
        program = src
        for i, argv in enumerate(steps):
            dest = out if i+1 == len(steps) else first
            assert joint["invoke"](exe, program, dest, argv)
            program = dest
        if label != "flags_first":
            assert moved.sha(out) == oracle["emitted"]
        assert joint["observe"](fixtures, src, out, path, True, True) == oracle["package"]
        read = h["joint"]["observations"](fixtures, src, out, env)
        assert read["same_debug"] == 1 and read["debug"] == oracle["debug"]
        assert [read["fixed_init"], read["active_init"]] == oracle["first_init"]
        assert [read["fixed_fini"], read["active_fini"]] == oracle["first_fini"]
        assert read["file_fini_dispatch"] == oracle["hits"][2:]
        fresh = symbol_members(out)
        assert all(fresh[k][0] != old[0] and fresh[k][1] == old[1] for k, old in symbols.items())
        if label == "flags_first":
            probe = {"LD_PRELOAD": f"{fixtures}/live.so:{fixtures}/arrays.so",
                     "ORIGINAL_DEBUG_SLOT": str(read["debug"]), "ORIGINAL_INIT_SLOT": str(tags[25]),
                     "ORIGINAL_FINI_SLOT": str(tags[26]), "LD_LIBRARY_PATH": h["libdir"]}
            paired["calls"](out, oracle["hits"], probe, read, work / "trace.gdb")
        if src.name == "zlib-debug":
            for argv in ([], ["skip-check"]):
                p = moved.run(out, *argv, env=env, check=False)
                assert (p.returncode, p.stdout) == (0, b"42 1.3.2 relocated package\n")
        results[label] = [moved.sha(out), out.stat().st_size]
    if src.name != "zlib-debug":
        equal = paired["trial"](work, fixtures, exe, src, True)
        assert joint["invoke"](exe, work/src.name, out, named + numeric)
        assert moved.sha(out) == equal["emitted"] and equal["first_init"][0] == equal["first_init"][1]
    return {"observations": oracle, "schedules": results}


def relocated_cell(work, exe, src):
    first, out = (work / "relocated/bin" / n for n in ("relfirst", "relout"))
    assert joint["invoke"](exe, src, first, ["--set-rpath", moved.REQUESTED])
    data = bytearray(first.read_bytes())
    tags, _, _, _, _, read = h["s"]["h"]["image"](data)
    slot = tags[25]
    target, = struct.unpack("<Q", read(slot, 8))
    rela, = [s for _,s in h["directory"](data)[3] if s[1] == 4 and s[3] == tags[7]]
    struct.pack_into("<QQq", data, rela[4], slot, 1027, target)
    first.write_bytes(data)
    assert moved.run(first).stdout == b"42 1.3.2 relocated package\n"
    assert not joint["invoke"](exe, first, out, ["--no-default-lib"])
    return {"source": moved.sha(first), "destination": slot, "value": target}


def replay(work):
    build = work / "build"
    build.mkdir()
    exe = h["build"](build, True)
    editor = build / "editor"
    before = cost(exe)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "array-rows.patch"], cwd=editor, check=True)
    env = os.environ | {"PATH": str(h["s"]["h"]["SDK"]) + ":" + os.environ["PATH"]}
    subprocess.run(["lake", "build", "patchelf"], cwd=editor, env=env, stdout=sys.stderr, check=True)
    subprocess.run([sys.executable, "-B", HERE / "audit.py", editor], stdout=sys.stderr, check=True)
    # The maintained driver reads additional fixtures relative to the project checkout.
    tests = h["s"]["ROOT"] / "editor/tests"
    for src in (editor / "tests").iterdir():
        if src.suffix in (".py", ".c"):
            assert src.read_bytes() == (tests / src.name).read_bytes()
    subprocess.run([sys.executable, "-B", tests / "comparison.py", exe], stdout=sys.stderr, check=True)
    fixtures = work / "fixtures"
    fixtures.mkdir()
    h["prepare"](fixtures)
    h["mutate"](fixtures)
    existing = h["check"](fixtures, exe, "demand")
    previous = json.loads((HERE / "result.json").read_bytes())["demand"]
    assert existing.keys() == previous.keys()
    assert all(existing[k] == previous[k] for k in existing if k != "native")
    shutil.copytree(fixtures / "installed", work / "relocated")
    (work / "relocated/bin").mkdir()
    (work / "prefix").symlink_to(work / "relocated")
    for name in ("compress-client.c", "vexe.map"):
        shutil.copyfile(fixtures / name, work / name)
    client, _, _ = runpy.run_path(str(HERE / "linked-pages.py"))["compiled_debug_source"](work)
    expected = json.loads((HERE / "linked-pages.json").read_bytes())["compiled_debug_client"]["runs"]["original"]
    assert moved.sha(client) == expected["file"]
    cases = {src.name: scheduled(work, fixtures, exe, src) for src in [fixtures / "vexe", fixtures / "zlib-first", client]}
    def totals(c):
        return {k: c[k] for k in ("bytes", "sha256", "lines", "source_bytes")}
    return {"before": totals(before), "after": totals(cost(exe)), "cases": cases,
            "relocated_cell": relocated_cell(work, exe, client)}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-stored-callbacks-") as root:
        print(json.dumps(replay(Path(root)), indent=2))
