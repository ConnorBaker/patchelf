"""Interpret an explicit AArch64 default page size in the joint first-path request."""
import argparse
import json
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
old = runpy.run_path(str(HERE / "check.py"))
src, run, pin = old["src"], old["run"], old["pin"]


def build(work):
    frozen = work / "frozen"
    frozen.mkdir()
    for name in ("FirstRunpath.lean", "entry.patch"):
        path = (HERE.parent / name).relative_to(src["ROOT"])
        (frozen / name).write_bytes(run("git", "show", f"{pin['source']}:{path}", cwd=src["ROOT"]).stdout)
    run("patch", "-s", "-p1", "-i", HERE / "effective.patch", cwd=frozen)
    return src["build"](work, frozen)


def inspect(tool, options, original, output):
    output.write_bytes(b"retained output")
    result = run(tool, *options, "--output", output, original, check=False)
    if result.returncode:
        assert result.returncode == 1 and output.read_bytes() == b"retained output"
        assert result.stderr == b"patchelf: no suitable startup DYNAMIC mapping\n"
        return result.stdout, None
    assert not result.stderr
    output.chmod(0o755)
    return result.stdout, src["digest"](output)


def check(work, native):
    fixture = work / "fixture"
    fixture.mkdir()
    old["moved"].build(fixture)
    source, out = fixture / "vexe", work / "out"
    before = json.loads((HERE / "result.json").read_text())
    assert src["digest"](source) == before["original"]
    selected = src["ROOT"] / "editor/.lake/build/bin/patchelf"
    upstream = fixture / "upstream"
    assert src["digest"](upstream) == before["natives"]["upstream"]
    assert src["digest"](selected) == before["natives"]["release"]
    target = old["path"]
    old_build = work / "previous-build"
    old_build.mkdir()
    joint = old["package"]["build_pinned"](old_build, pin["source"])
    assert src["digest"](joint) == pin["native"]
    successes = {}
    for size in (None, 4096, 65536):
        page = ["--page-size", str(size)] if size else []
        key = f"page-{size}" if size else "set"
        output = before["results"]["candidate"]["set"]
        expected = {"upstream": before["results"]["upstream"][key], "release": None,
                    "joint": output if size is None else None,
                    "effective": output if size in (None, 65536) else None}
        for print_original in (False, True):
            printed = ["--print-rpath"] if print_original else []
            for op in ("--set-rpath", "--add-rpath"):
                args = [*page, *printed, op, target]
                for name, tool in [("upstream", upstream), ("release", selected), ("joint", joint), ("effective", native)]:
                    stdout, sha = inspect(tool, args, source, out)
                    assert stdout == (b"\n" if print_original else b"")
                    assert sha == expected[name]
                    if sha:
                        assert run(tool, "--print-rpath", out).stdout == target.encode() + b"\n"
                        assert run(out).stdout == b"42"
                    successes.setdefault(name, {})[str(size or "default")] = sha
    control = work / "previous"
    c = work / "previous.c"
    c.write_text("int main(void) { return 0; }\n")
    run("cc", "-Wl,--enable-new-dtags,-rpath,/old/provider/path", "-o", control, c)
    spare = work / "spare"
    run("cc", "-no-pie", "-fno-pie", "-Wl,--spare-dynamic-tags=4", c, "-o", spare)
    assert run(selected, "--print-rpath", spare).stdout == b"\n"
    controls = {}
    for label, tool in [("release", selected), ("joint", joint), ("effective", native)]:
        all_earlier = {}
        for page in ([], ["--page-size", "65536"]):
            for printed in ([], ["--print-rpath"]):
                args = page + printed + ["--set-rpath", "/lib/current"]
                for original, old_path in ((control, b"/old/provider/path"), (spare, b"")):
                    stdout, sha = inspect(tool, args, original, out)
                    assert stdout == (old_path + b"\n" if printed else b"")
                    assert sha and run(tool, "--print-rpath", out).stdout == b"/lib/current\n"
                    assert run(out).stdout == b""
                    assert sha == all_earlier.setdefault(original.name, sha)
                args = page + printed + ["--set-rpath", "/lib/" + "r"*3000]
                assert inspect(tool, args, source, out) == (b"\n" if printed else b"", None)
        controls[label] = all_earlier
    assert controls["release"] == controls["joint"] == controls["effective"]
    for flag in ("--force-rpath", "--no-clobber-old-sections"):
        for page in ([], ["--page-size", "65536"]):
            assert inspect(native, [*page, flag, "--set-rpath", target], source, out) == (b"", None)
    cost = src["native_cost"](native)
    return {"source": pin["source"], "patch": src["digest"](HERE / "effective.patch"), "native": cost["sha256"],
            "linked_project_lean": cost["project_lean_lines"], "native_adapter": cost["native_adapter"], "native_bytes": cost["bytes"],
            "set_add_printed_and_bare": successes, "controls": {f.name: src["digest"](f) for f in (control, spare)},
            "previous_winner": controls}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, help="Leave the cold build in a supplied empty directory.")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-page-replay-") as tmp:
        work = Path(tmp)
        native = build(args.build_dir.resolve() if args.build_dir else work)
        print(json.dumps(check(work, native), indent=2))
