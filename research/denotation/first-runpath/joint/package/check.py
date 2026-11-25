"""Read the debugger and both original array slots while the relocated package runs."""
import argparse
import json
from pathlib import Path
import re
import runpy
import shutil
import struct
import tempfile

HERE = Path(__file__).resolve().parent
FIRST = HERE.parents[1]
package = runpy.run_path(str(FIRST / "package/check.py"))
source = runpy.run_path(str(FIRST / "construction/replay.py"))
moved, installed = (package[key] for key in ("moved", "installed_zlib"))


def observations(work, original, file, env):
    tags, _, debug, _, _, _ = source["h"]["image"](original.read_bytes())
    probe = moved.run(file, env=env | {
        "LD_PRELOAD": f"{work}/live.so:{work}/arrays.so",
        "ORIGINAL_DEBUG_SLOT": str(debug),
        "ORIGINAL_INIT_SLOT": str(tags[25]),
        "ORIGINAL_FINI_SLOT": str(tags[26]),
    })
    result = {key: int(value) for key, value in re.findall(r"([a-z_]+)=(\d+)", probe.stderr.decode())}
    assert result["live"] == 1 and result["value"] == 42
    emitted, _, _, _, _, lookup = source["h"]["image"](file.read_bytes())
    array = lookup(emitted[26], emitted[28])
    callbacks = [address for (address,) in struct.iter_unpack("<Q", array)]
    order = callbacks[::-1] + ([emitted[13]] if 13 in emitted else [])
    return {"file": moved.sha(file), "stdout": probe.stdout.decode(),
            "file_fini_dispatch": order, **result}


def retained(before, after, first):
    assert before["debug"] == after["debug"] and before["page"] == after["page"] == 4096
    for observed in (before, after):
        assert observed["live"] == observed["old_live"] == observed["same_debug"] == 1
        assert observed["writable"] == observed["old_writable"] == 0
    for field in ("fixed_init", "fixed_fini", "active_init", "file_fini_dispatch"):
        assert before[field] == after[field]
    assert (before["active_fini"] != after["active_fini"]) == first


def check(work, exe):
    baseline = package["check"](work, exe)
    moved.run("cc", "-shared", "-fPIC", "-Wall", "-Werror", source["PRIOR"] / "readers/arrays.c",
              "-o", work / "arrays.so")
    result = {}
    for label, record in baseline["subjects"]["candidate"].items():
        fields = ("source", "edit", "source_slot_for_setRunpath_equation", "withdrawn_status", "moved_stdout")
        result[label] = {key: record[key] for key in fields}
        assert record["edit"]["status"] == 0
        prefix = work / ("z-" + label + "-candidate-relocated")
        provider = prefix / "lib" / installed.SONAME
        assert not provider.exists() and record["withdrawn_status"] == 127
        shutil.copyfile(work / "installed/lib" / installed.SONAME, provider)
        assert moved.sha(provider) == baseline["providers"]["lib"]["installed_sha256"]
        original, final = prefix / "bin/original", prefix / "bin/edited"
        before = observations(work, original, original, moved.FIXED | {"LD_LIBRARY_PATH": str(prefix / "old")})
        after = observations(work, original, final, moved.FIXED)
        assert after["file"] == record["edit"]["file"] and after["stdout"] == record["moved_stdout"]
        assert before["fixed_init"] == before["active_init"] and before["fixed_fini"] == before["active_fini"]
        retained(before, after, label == "first")
        result[label].update(original_observations=before, moved_observations=after,
                             moved_bindings=record["process"]["bindings"])
    original, edited = work / "vexe", work / "official-edited"
    fact = moved.write(exe, original, edited, source["path"], "")
    result["official"] = {"source": moved.sha(original), "edit": fact}
    assert fact["status"] == 0
    edited.chmod(0o755)
    before, after = [observations(work, original, f, moved.FIXED) for f in (original, edited)]
    retained(before, after, True)
    addresses = [moved.versions(f) for f in (original, edited)]
    assert addresses[0] != addresses[1]
    result["official"].update(original_observations=before, edited_observations=after, definition_addresses=addresses)
    return {"native": moved.sha(exe), "selected": baseline["executables"]["selected"],
            "sources": baseline["providers"], "cases": result}


def build_pinned(work, revision):
    frozen = work / "sources"
    frozen.mkdir()
    for name in ("FirstRunpath.lean", "entry.patch"):
        path = (HERE.parent / name).relative_to(source["ROOT"])
        contents = moved.run("git", "show", f"{revision}:{path}", cwd=source["ROOT"]).stdout
        (frozen / name).write_bytes(contents)
    return source["build"](work, frozen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path, nargs="?")
    parser.add_argument("--historical", action="store_true", help="Reproduce the original joint candidate.")
    args = parser.parse_args()
    expected = json.loads((HERE / "results.json").read_text())
    revision = "6c769c6aae85af11fa7c8f8c44c5a4ed00831344"
    historical = args.historical or (args.native and moved.sha(args.native) == expected["native"])
    if not historical:
        aligned = json.loads((HERE / "aligned.json").read_text())
        assert moved.sha(HERE / "results.json") == aligned["matched_records_sha256"]
        revision = aligned["source"]
        expected["native"] = aligned["native"]
    with tempfile.TemporaryDirectory(prefix="patchelf-debug-package-") as tmp:
        work = Path(tmp)
        native = args.native.resolve(strict=True) if args.native else build_pinned(work, revision)
        assert moved.sha(native) == expected["native"]
        actual = check(work, native)
        assert actual == expected
        print(f"Reproduced all three package records on {actual['native']}.")
