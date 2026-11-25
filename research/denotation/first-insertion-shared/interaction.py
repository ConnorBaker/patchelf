"""Check a first RUNPATH and DF_1_NODEFLIB together on the same original."""

import argparse
import json
import runpy
import shutil
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
helpers = runpy.run_path(str(HERE / "meaning/check.py"))
moved = helpers["moved"]


def invoke(editor, original, output, argv):
    output.write_bytes(b"previous destination")
    digest = moved.sha(original)
    proc = moved.run(editor, *argv, "--output", output, original, check=False)
    assert digest == moved.sha(original)
    previous = (
        moved.run(helpers["baseline"](), "--print-rpath", original).stdout
        if "--print-rpath" in argv
        else b""
    )
    assert proc.stdout == previous
    if proc.returncode:
        assert proc.returncode == 1 and output.read_bytes() == b"previous destination"
        return False
    assert not proc.stderr
    output.chmod(0o755)
    return True


def observe(fixtures, original, out, request, named, numeric):
    _, rows = helpers["table"](out)
    tags = dict(rows)
    assert bool(tags.get(helpers["FLAGS"], 0) & helpers["NODEFLIB"]) == numeric
    original_tags = dict(helpers["table"](original)[1])
    assert tags.get(helpers["FLAGS"], 0) == original_tags.get(helpers["FLAGS"], 0) | (
        helpers["NODEFLIB"] if numeric else 0
    )
    previous_path = moved.run(helpers["baseline"](), "--print-rpath", original).stdout
    assert moved.run(helpers["baseline"](), "--print-rpath", out).stdout == (
        (request + "\n").encode() if named else previous_path
    )
    base = moved.FIXED.copy()
    ordinary = moved.run(out, env=base, check=False)
    package = original.name.startswith("zlib-")
    if numeric or (package and not named and previous_path == b"\n"):
        assert ordinary.returncode == 127
    else:
        assert ordinary.returncode == 0
    search = [helpers["libdir"]] if numeric else []
    if package and not named:
        search.insert(0, str(out.parents[1] / "old"))
    if search:
        base["LD_LIBRARY_PATH"] = ":".join(search)
    live = helpers["joint"]["observations"](fixtures, original, out, base)
    expected = "42"
    if package:
        expected += (" 1.3.2" if named else " 1.3") + " relocated package\n"
    assert live["stdout"] == expected
    if package:
        provider = out.parents[1] / ("lib" if named else "old") / helpers["installed"].SONAME
        bound = helpers["joint"]["package"]["bindings"](out, provider.parent, base)
        assert bound["stdout"] == expected
    return {
        "ordinary": ordinary.returncode,
        "with_dependencies": expected,
        "original_debug_slot_live": live["same_debug"],
        "rows": len(rows),
        "legacy_fini": 13 in tags,
    }


def debugger_provider(program, provider):
    commands = [
        "set disable-randomization off",
        "set environment LD_LIBRARY_PATH " + helpers["libdir"],
        "start",
        "break uncompress2",
        "continue",
        'python print("provider-at-breakpoint", gdb.solib_name(gdb.selected_frame().pc()))',
    ]
    args = [word for cmd in commands for word in ("-ex", cmd)]
    probe = moved.run(
        "gdb",
        "-nx",
        "-batch",
        "-iex",
        "set debuginfod enabled off",
        *args,
        "--args",
        program,
        env=moved.FIXED,
    )
    hits = [
        line.removeprefix("provider-at-breakpoint ")
        for line in probe.stdout.decode().splitlines()
        if line.startswith("provider-at-breakpoint ")
    ]
    assert len(hits) == 1 and provider.samefile(hits[0])
    return provider.name


def check(fixtures, editors, work):
    install = work / "prefix"
    shutil.copytree(fixtures / "installed", install)
    (install / "bin").mkdir()
    install = install.rename(work / "relocated")
    results = {"editors": {k: moved.sha(v) for k, v in editors.items()}, "subjects": {}}
    now = work / "zlib-now"
    for filename in ["vexe.map", "compress-client.c"]:
        shutil.copyfile(fixtures / filename, work / filename)
    moved.run(
        "cc",
        "-O0",
        "-no-pie",
        "-fno-pie",
        "-fuse-ld=lld",
        "-rdynamic",
        "-Wl,--version-script=vexe.map",
        "-Wl,-z,now",
        "compress-client.c",
        "-Lrelocated/lib",
        "-l:" + helpers["installed"].SONAME,
        "-o",
        now.name,
        cwd=work,
    )
    for original in [fixtures / "vexe", fixtures / "zlib-first", now, fixtures / "zlib-existing"]:
        name = original.name
        request = helpers["s"]["path"] if name == "vexe" else moved.REQUESTED
        old_tags = dict(helpers["table"](original)[1])
        has_flags = helpers["FLAGS"] in old_tags
        has_path = 29 in old_tags
        assert (has_flags, has_path) == (name == "zlib-now", name == "zlib-existing")
        named, numeric = ["--set-rpath", request], ["--no-default-lib"]
        bin_dir = install / "bin"
        out, first = bin_dir / "app", bin_dir / "first"
        subject = {"source": moved.sha(original), "editors": {}}
        for label, editor in editors.items():
            combined_success = label == "upstream" or (label != "selected" and (has_path or has_flags))
            single = []
            for key, argv in [("path", named), ("number", numeric)]:
                ok = invoke(editor, original, out, argv)
                assert ok == (label != "selected" or (has_path if key == "path" else has_flags))
                if ok:
                    observe(fixtures, original, out, request, key == "path", key == "number")
                    single.append(key)
            joint = []
            for argv in [named + numeric, numeric + named]:
                for printing in [[], ["--print-rpath"]]:
                    ok = invoke(editor, original, out, printing + argv)
                    assert ok == combined_success
                    if ok:
                        joint.append(
                            (moved.sha(out), observe(fixtures, original, out, request, True, True))
                        )
                shutil.copy2(original, out)
                proc = moved.run(editor, *argv, out, check=False)
                assert proc.returncode == (0 if ok else 1)
                assert moved.sha(out) == (joint[-1][0] if ok else moved.sha(original))
            assert not joint or all(pair == joint[0] for pair in joint)
            if joint and name.startswith("zlib-"):
                joint[0][1]["gdb_breakpoint"] = debugger_provider(
                    out, install / "lib" / helpers["installed"].SONAME
                )
            sequential = []
            for a, b in [(named, numeric), (numeric, named)]:
                ok = invoke(editor, original, first, a)
                second = ok and invoke(editor, first, out, b)
                assert second == combined_success
                if second:
                    observe(fixtures, original, out, request, True, True)
                sequential.append([ok, second if ok else None])
            subject["editors"][label] = {
                "single": single,
                "combined": joint[0][1] if joint else False,
                "separate_in_both_orders": sequential,
            }
        results["subjects"][name] = subject
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--loan", type=Path, help="existing meaning/check.py build and fixtures")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-rows-") as temp:
        work = Path(temp)
        if args.loan:
            fixtures = args.loan / "packages"
            natives = [
                args.loan / path / "editor/.lake/build/bin/patchelf" for path in ("build", "second")
            ]
        else:
            fixtures = work / "packages"
            fixtures.mkdir()
            helpers["prepare"](fixtures)
            natives = []
            for name, demand in [("uniform", False), ("demand", True)]:
                build_dir = work / name
                build_dir.mkdir()
                natives.append(helpers["build"](build_dir, demand))
        editors = {
            "upstream": fixtures / "upstream",
            "selected": helpers["baseline"](),
            "uniform": natives[0],
            "demand": natives[1],
        }
        print(json.dumps(check(fixtures, editors, work), indent=2))
