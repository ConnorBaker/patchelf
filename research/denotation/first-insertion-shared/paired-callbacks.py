"""Test two encodings of the original startup and shutdown call sequences."""

import json
import os
import re
import runpy
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
joint = runpy.run_path(str(HERE / "interaction.py"))
helpers = joint["helpers"]
moved = helpers["moved"]
word = struct.Struct("<Q")
program = struct.Struct("<IIQQQQQQ")
section = struct.Struct("<IIQQQQIIQQ")


def fold_initializer(first, output):
    """On these fixed-base files, prepend the legacy entry to a copy of the init array."""
    data = bytearray(first.read_bytes())
    phoff, shoff, programs, sections = helpers["directory"](data)
    dynamic, rows = helpers["table"](first)
    tags = dict(rows)
    ((li, load),) = [(i, p) for i, p in programs if p[0] == 1 and p[2] <= dynamic[2] < p[2] + p[5]]
    ((ii, array),) = [(i, s) for i, s in sections if s[1] == 14]
    assert tags[25] == array[3] and tags[27] == array[5] == 8
    assert 12 in tags and 13 not in tags and 29 in tags and helpers["FLAGS"] not in tags
    cells = word.pack(tags[12]) + data[array[4] : array[4] + array[5]]
    pos, va = load[2] - len(cells), load[3] - len(cells)
    assert pos >= 65536 and va % array[8] == pos % array[8] == 0
    assert all(
        pos // q == load[2] // q and va // q == load[3] // q for q in (4096, 8192, 16384, 32768, 65536)
    )
    assert all(p[0] != 1 or max(p[3], va) >= min(p[3] + p[6], load[3]) for i, p in programs if i != li)
    for _, rel in sections:
        if rel[1] == 4:
            assert rel[9] == 24
            destinations = [word.unpack_from(data, i)[0] for i in range(rel[4], rel[4] + rel[5], rel[9])]
            assert all(
                (target + 8 <= va or load[3] <= target)
                and (target + 8 <= array[3] or array[3] + array[5] <= target)
                for target in destinations
            )
    data[pos : pos + len(cells)] = cells
    for i in (2, 3, 4):
        load[i] -= len(cells)
    for i in (5, 6):
        load[i] += len(cells)
    program.pack_into(data, phoff + li * program.size, *load)
    replacements = {
        12: (helpers["FLAGS"], helpers["NODEFLIB"]),
        25: (25, va),
        27: (27, len(cells)),
    }
    for i, (tag, _) in enumerate(rows):
        if tag in replacements:
            struct.pack_into("<QQ", data, dynamic[2] + 16 * i, *replacements[tag])
    # The local object and mapping symbol continue to identify the copied original member.
    symbols = []
    for _, sym in sections:
        if sym[1] in (2, 11):
            for at in range(sym[4], sym[4] + sym[5], sym[9]):
                if struct.unpack_from("<H", data, at + 6)[0] == ii:
                    assert sym[1] == 2 and word.unpack_from(data, at + 8)[0] == array[3]
                    symbols.append(at)
                    word.pack_into(data, at + 8, va + 8)
    assert len(symbols) == 2
    array[3:6] = [va, pos, len(cells)]
    section.pack_into(data, shoff + ii * section.size, *array)
    output.write_bytes(data)
    output.chmod(0o755)


def calls(file, addresses, env, readings, script):
    commands = [
        "set startup-with-shell off",
        *(f"set environment {key} {value}" for key, value in env.items()),
    ]
    for address in dict.fromkeys(addresses):
        commands += [
            f"break *{address}",
            "commands",
            "silent",
            'printf "callback %lu\\n", (unsigned long)$pc',
            "continue",
            "end",
        ]
    script.write_text("\n".join([*commands, "run"]) + "\n")
    p = moved.run(
        "gdb",
        "-nx",
        "-batch",
        "-iex",
        "set debuginfod enabled off",
        "-ex",
        "set disable-randomization off",
        "-x",
        script,
        "--args",
        file,
        env=moved.FIXED,
        check=False,
    )
    assert p.returncode == 0, (p.stdout, p.stderr)
    hits = list(map(int, re.findall(rb"^callback (\d+)$", p.stdout, re.MULTILINE)))
    assert hits == addresses and b"exited normally" in p.stdout, (
        hits,
        addresses,
        p.stdout,
    )
    fields = {
        field.decode(): int(value) for field, value in re.findall(rb"([a-z_]+)=(\d+)", p.stderr + p.stdout)
    }
    for field in [
        "debug",
        "live",
        "same_debug",
        "fixed_init",
        "fixed_fini",
        "active_init",
        "active_fini",
    ]:
        assert fields[field] == readings[field]


def trial(work, fixtures, native, source, same_first):
    name = source.name
    tags, _, _, _, _, read = helpers["s"]["h"]["image"](source.read_bytes())
    (old_first,) = word.unpack(read(tags[25], 8))
    (old_fini,) = word.unpack(read(tags[26], 8))
    if same_first:
        dynamic, rows = helpers["table"](source)
        (index,) = [i for i, (tag, _) in enumerate(rows) if tag == 12]
        copy = work / name
        helpers["change"](source, copy, dynamic[2] + 16 * index + 8, old_first)
        source = copy
        tags, _, _, _, _, _ = helpers["s"]["h"]["image"](source.read_bytes())
    order = [tags[12], old_first, old_fini, tags[13]]
    install = work / "relocated"
    request = helpers["s"]["path"] if name == "vexe" else moved.REQUESTED
    first, output = install / "bin/first", install / "bin/result"
    assert joint["invoke"](native, source, first, ["--set-rpath", request])
    fold_initializer(first, output)
    meaning = joint["observe"](fixtures, source, output, request, True, True)
    env = moved.FIXED | {"LD_LIBRARY_PATH": helpers["libdir"]}
    original_env = env | {"LD_LIBRARY_PATH": str(install / "old") + ":" + helpers["libdir"]}
    observations = helpers["joint"]["observations"]
    before = observations(fixtures, source, source, original_env)
    after = observations(fixtures, source, output, env)
    probe = {
        "LD_PRELOAD": f"{fixtures}/live.so:{fixtures}/arrays.so",
        "ORIGINAL_INIT_SLOT": str(tags[25]),
        "ORIGINAL_FINI_SLOT": str(tags[26]),
        "ORIGINAL_DEBUG_SLOT": str(before["debug"]),
    }
    for file, context, readings in [
        (source, original_env, before),
        (output, env, after),
    ]:
        calls(
            file,
            order,
            probe | {"LD_LIBRARY_PATH": context["LD_LIBRARY_PATH"]},
            readings,
            work / "trace.gdb",
        )
    for field in [
        "debug",
        "live",
        "old_live",
        "same_debug",
        "fixed_init",
        "fixed_fini",
        "file_fini_dispatch",
        "page",
        "writable",
        "old_writable",
    ]:
        assert before[field] == after[field]
    assert before["same_debug"] == 1 and before["old_writable"] == after["writable"] == 0
    assert before["active_fini"] == old_fini and after["active_fini"] == tags[13]
    assert before["active_init"] == old_first and after["active_init"] == tags[12]
    assert (before["active_init"] == after["active_init"]) == same_first
    return {
        "source": moved.sha(source),
        "emitted": moved.sha(output),
        "hits": order,
        "debug": after["debug"],
        "first_init": [before["active_init"], after["active_init"]],
        "first_fini": [before["active_fini"], after["active_fini"]],
        "package": meaning,
    }


def check(work):
    fixtures = work / "fixtures"
    fixtures.mkdir()
    helpers["prepare"](fixtures)
    folder = work / "build"
    folder.mkdir()
    native = helpers["build"](folder, True)
    assert moved.sha(native) == "7c600f642d5bda533ad0b0848f068608ee09f0faeff2e6ebad68e474484348f7"
    hashes = json.loads((HERE / "interaction.json").read_text())["subjects"]
    assert all(moved.sha(fixtures / name) == hashes[name]["source"] for name in ("vexe", "zlib-first"))
    shutil.copytree(fixtures / "installed", work / "relocated")
    (work / "relocated/bin").mkdir()
    proof = HERE.parent / "first-runpath/finalizers/Finalizers.lean"
    shutil.copyfile(proof, work / proof.name)
    sdk = helpers["s"]["h"]["SDK"]
    env = {"PATH": str(sdk) + ":" + os.defpath, "LEAN_PATH": str(work)}
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-o", "Finalizers.olean", proof.name],
        cwd=work,
        env=env,
        check=True,
    )
    subprocess.run(["leanchecker", "--fresh", "Finalizers"], cwd=work, env=env, check=True)
    result = {
        name: {
            label: trial(work, fixtures, native, fixtures / name, equal)
            for label, equal in [("original", False), ("coincident", True)]
        }
        for name in ["vexe", "zlib-first"]
    }
    install = work / "relocated"
    (work / "prefix").symlink_to(install)
    for filename in ("compress-client.c", "vexe.map"):
        shutil.copyfile(fixtures / filename, work / filename)
    source, _, _ = runpy.run_path(str(HERE / "meaning/linked-pages.py"))["compiled_debug_source"](work)
    baseline = json.loads((HERE / "meaning/linked-pages.json").read_text())["compiled_debug_client"]["runs"]
    assert moved.sha(source) == baseline["original"]["file"]
    observed = trial(work, fixtures, native, source, False)
    watched = {}
    for key, file in [("original", source), ("first", install / "bin/first"), ("combined", install / "bin/result")]:
        dirs = (str(install / "lib") + ":" if key == "original" else "") + helpers["libdir"]
        env = moved.FIXED | {"LD_LIBRARY_PATH": dirs}
        runs = [moved.run(file, *args, env=env, check=False) for args in ([], ["skip-check"])]
        assert all((proc.returncode, proc.stdout) == (0, b"42 1.3.2 relocated package\n") for proc in runs)
        watched[key] = {"file": moved.sha(file), "watched": runs[0].returncode, "control": runs[1].returncode}
    result["compiled_debug_client"] = {"observations": observed, "runs": watched}
    return result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-forward-callbacks-") as temp:
        print(json.dumps(check(Path(temp)), indent=2))
