"""Build the full CLI with joint SHRINK realization and replay installed Nix libpng."""
from pathlib import Path
import io
import json
import os
import runpy
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE / "nix-libpng.py"))
R, SDK, REL, sha, cmd = (P[k] for k in ("ROOT", "SDK", "RELEASE", "sha", "cmd"))
JOINT = "64889c82a73554a87a8cb2d5fa6e8c54e21ce281"
BAT = "4af7237d146261353907b06a01b6f3fc06cfa067"
OLD = "/nix/store/0000000000000000000000000000000a-unused"


def build(w):
    archived = sp.check_output(["git", "-C", R, "archive", REL, "editor/Main.lean", "editor/Editor",
                                "editor/lakefile.lean", "editor/lake-manifest.json", "editor/lean-toolchain"])
    with tarfile.open(fileobj=io.BytesIO(archived)) as a:
        a.extractall(w, filter="data")
    pkg = w / "editor"
    battery = "Batteries/Tactic/OpenPrivate.lean"
    (pkg / battery).parent.mkdir(parents=True)
    (pkg / battery).write_bytes(sp.check_output(["git", "-C", R / "editor/proofs/.lake/packages/batteries",
                                                "show", BAT + ":" + battery]))
    research = [P["FIXED"] / "FixedSpelling.lean", HERE / "JointSpelling.lean"]
    for s in research:
        (pkg / s.name).write_bytes(sp.check_output(["git", "-C", R, "show", JOINT + ":" + str(s.relative_to(R))]))
    cmd("patch", "--silent", "Main.lean", HERE / "nix-shrink.patch", cwd=pkg)
    config = pkg / "lakefile.lean"
    globs = "#[.submodules `Editor, .one `Main]"
    text = config.read_text()
    assert text.count(globs) == 1
    config.write_text(text.replace(globs, globs[:-1] + ", .one `Batteries.Tactic.OpenPrivate, .one `FixedSpelling, .one `JointSpelling]"))
    env = os.environ | {"PATH": str(SDK) + ":" + os.defpath}
    run = sp.run(["lake", "build", "patchelf"], cwd=pkg, env=env, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    return pkg / ".lake/build/bin/patchelf"


CHOICE = """import JointSpelling
import Editor.ResolutionCache
open Editor
def main (args : List String) : IO Unit := do
  let [src, dst, goal] := args | throw (IO.userError "expected original, output, goal")
  let bytes ← IO.FS.readBinFile src
  let input ← if Dynamic.cacheMarker bytes then IO.ofExcept (ResolutionNote.drop bytes) else pure bytes
  match JointSpelling.realize input (Dynamic.setSearchPath false goal.toUTF8) with
  | .ok out => IO.FS.writeBinFile dst out
  | .error e => IO.println e
"""


def realize(work, source, goal):
    script = work / "Choice.lean"
    script.write_text(CHOICE)
    out = work / "choice.so"
    out.unlink(missing_ok=True)
    env = P["ENV"] | {"PATH": str(SDK) + ":" + os.defpath, "LEAN_PATH": str(work / "editor/.lake/build/lib/lean")}
    p = cmd("lean", "-DwarningAsError=true", "--run", script, source, out, goal, env=env)
    return (out.read_bytes(), None) if out.exists() else (None, p.stdout.strip())


def costs(binary, work):
    pkg = work / "editor"
    rsp = binary.with_suffix(".rsp").read_text().splitlines()
    sources = {}
    for arg in rsp:
        if arg.endswith('.c.o.export"'):
            path = Path(arg.strip('"')).relative_to(pkg / ".lake/build/ir")
            source = str(path).removesuffix(".c.o.export") + ".lean"
            sources[source] = len((pkg / source).read_bytes().splitlines())
    assert {"Main.lean", "JointSpelling.lean", "FixedSpelling.lean", "Batteries/Tactic/OpenPrivate.lean",
            "Editor/Output.lean", "Editor/SearchPath.lean", "Editor/Dynamic.lean"} <= sources.keys()
    assert str(pkg / ".lake/build/c/output.o") in binary.with_suffix(".rsp").read_text()
    sources["Editor/output.cpp"] = len((pkg / "Editor/output.cpp").read_bytes().splitlines())
    selected_bytes = P["EDITOR"].stat().st_size
    before = len(sp.check_output(["git","-C",R,"show",REL + ":editor/Main.lean"]).splitlines())
    project_delta = sources["Main.lean"] - before + sources["JointSpelling.lean"] + sources["FixedSpelling.lean"]
    return {"editor_source":REL, "research_source":JOINT, "batteries_source":BAT,
            "abi_adapter_sha256":sha(pkg/"Editor/output.cpp"), "entry_patch_sha256":sha(HERE/"nix-shrink.patch"),
            "selected_bytes":selected_bytes, "selected_sha256":sha(P["EDITOR"]), "upstream_source":P["UPSTREAM"],
            "net_project_lean_lines":project_delta,
            "native_bytes": binary.stat().st_size, "native_sha256": sha(binary),
            "link_inputs_lines": sources, "link_source_total": sum(sources.values()),
            "sources_sha256": {n:sha(pkg / n) for n in ["Main.lean", "JointSpelling.lean", "FixedSpelling.lean", "Batteries/Tactic/OpenPrivate.lean"]}}


def benchmark(work, native):
    baseline, alternate = P["SOURCE"], P["ALTERNATE"]
    tools = {"joint": native, "selected": P["EDITOR"], "upstream": P["upstream"](work)}
    original = P["fields"](baseline)
    old_path, = original["runpath"]
    old_z = Path(old_path.split(":")[0]) / P["OLD"]
    kit = P["KIT"]
    (work / "notes.h").write_text(runpy.run_path(str(R / "editor/tests/resolution_note.py"))["NOTES"])
    cmd("cc", "-O2", "-I", work, kit / "png-reader.c", "-ldl", "-o", work / "reader")
    image = (work / "pixel")
    image.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                     "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    assert not Path(OLD).exists() and all(not (Path(OLD) / n).exists() for n in original["needed"])
    sources = {"original": baseline}
    for label, path in [("obsolete", OLD + ":" + old_path), ("private", OLD + ":$ORIGIN/lib")]:
        target = work / (label + ".so")
        cmd(tools["selected"], "--set-rpath", path, "--output", target, baseline)
        sources[label] = target
    stamp = 1234567890000000000
    records = {}
    for case, source in sources.items():
        before = P["fields"](source)
        assert before["runpath"] == [{"original": old_path, "obsolete": OLD+":"+old_path,
                                     "private": OLD+":$ORIGIN/lib"}[case]]
        goal = "$ORIGIN/lib" if case == "private" else old_path
        expected_joint, refusal = (None, None) if case == "original" else realize(work, source, goal)
        assert refusal is None
        source_process = None
        rows = {}
        for tool, exe in tools.items():
            prefix = work / "staging"
            (prefix / "lib").mkdir(parents=True)
            name = prefix / "libpng.so"
            shutil.copyfile(source, name)
            if case == "private":
                # Use the installed provider's recorded NEEDED spelling, without renaming it.
                shutil.copyfile(alternate, prefix / "lib" / P["OLD"])
            z = prefix / "lib" / P["OLD"] if case == "private" else old_z
            seen = observed(work, name, z)
            assert not source_process or source_process == seen
            source_process = seen
            os.utime(name, ns=(stamp,stamp))
            p = cmd(exe, "--shrink-rpath", name)
            assert not p.stdout and not p.stderr
            if tool == "joint" and case != "original":
                assert expected_joint == name.read_bytes()
            if case == "private":
                first = name.read_bytes()
                shutil.copyfile(source, name)
                combo = cmd(exe, "--print-rpath", "--shrink-rpath", name)
                assert combo.stdout == before["runpath"][0] + "\n" and name.read_bytes() == first
            same_mtime = name.stat().st_mtime_ns == stamp
            assert same_mtime == (case == "original")
            assert P["fields"](name) == (before | {"runpath":[goal]})
            assert observed(work, name, z) == seen
            moved = work / (case + "-" + tool)
            prefix.rename(moved)
            z = moved / "lib" / P["OLD"] if case == "private" else old_z
            after = observed(work, moved / name.name, z)
            assert after == seen
            output = (moved / name.name).read_bytes()
            retired_hash = Path(OLD).name[:32].encode()
            assert retired_hash not in output and (retired_hash in source.read_bytes()) == (case != "original")
            rows[tool] = {"size": len(output), "sha256": sha(moved / name.name), "original_mtime_preserved": same_mtime}
        records[case] = {"source_sha256":sha(source), "before_path":before["runpath"][0],
                         "after_path":goal, "process_original_output_and_moved":seen, "outputs":rows,
                         "joint_choice":"no publication" if case == "original" else "fresh JointSpelling.realize output matches file",
                         "print_then_shrink_same_output":True if case == "private" else None}
    # A malformed existing provider must interrupt lookup before any publication.
    bad = work / "bad"
    bad.mkdir()
    (bad / P["OLD"]).write_bytes(b"bad")
    malformed = work / "bad-source.so"
    cmd(tools["selected"], "--set-rpath", str(bad) + ":" + old_path, "--output", malformed, baseline)
    legacy = work / "legacy-source.so"
    cmd(tools["selected"], "--force-rpath", "--set-rpath", old_path, "--output", legacy, baseline)
    assert "(RPATH)" in cmd("readelf", "-Wd", legacy).stdout
    encoded, reason = realize(work, legacy, old_path)
    assert encoded is None and "requires existing RUNPATH" in reason
    records["legacy_joint_refusal"] = reason
    absent = work / "absent-source.so"
    cmd(tools["selected"], "--remove-rpath", "--output", absent, baseline)
    for case, source in [("malformed", malformed), ("legacy", legacy), ("absent", absent)]:
        rows = {}
        for tool, exe in tools.items():
            name = work / (case + "-" + tool + ".so")
            shutil.copyfile(source, name)
            os.utime(name, ns=(stamp, stamp))
            result = cmd(exe, "--shrink-rpath", name, check=False)
            same = name.read_bytes() == source.read_bytes()
            same_mtime = name.stat().st_mtime_ns == stamp
            if case == "malformed":
                assert result.returncode == 1 and same and same_mtime and "missing ELF header" in result.stderr, result
            elif case == "legacy":
                assert result.returncode == 0 and P["fields"](name)["runpath"] == [old_path]
                assert observed(work, name, old_z) == records["original"]["process_original_output_and_moved"]
            else:
                assert result.returncode == 0 and same and same_mtime
            rows[tool] = {"status":result.returncode, "same_bytes":same, "same_mtime":same_mtime,
                          "stderr":result.stderr.strip().replace(str(work), "$WORK")}
        records[case] = rows
    for case, source in [("cached_original", baseline), ("cached_obsolete", sources["obsolete"])]:
        cached = work / (case + "-source.so")
        cmd(tools["upstream"], "--build-resolution-cache", "--output", cached, source)
        assert P["fields"](cached)["cache_section"]
        unchanged = case == "cached_original"
        def mapped(name):
            seen = cmd(work / "reader", name, work / "pixel").stdout.splitlines()
            assert "pixel 112233ff" in seen and "zlib 1.3.2" in seen
            assert Path(next(x[9:] for x in seen if x.startswith("provider "))).samefile(old_z)
            return [x for x in seen if x.startswith("cache ")]
        old_cache = mapped(cached)
        assert len(old_cache) == 1
        choice, err = (None,None) if unchanged else realize(work, cached, old_path)
        if not unchanged:
            assert err is None, err
        rows = {}
        for label, exe in tools.items():
            name = work / (case + "-" + label + ".so")
            shutil.copyfile(cached, name)
            os.utime(name, ns=(stamp,stamp))
            cmd(exe,"--shrink-rpath",name)
            assert (name.stat().st_mtime_ns == stamp) == unchanged
            assert P["fields"](name)["cache_section"] == unchanged
            assert mapped(name) == (old_cache if unchanged else [])
            assert P["fields"](name)["runpath"] == [old_path]
            if label == "joint" and not unchanged:
                assert name.read_bytes() == choice
            rows[label] = {"bytes":name.stat().st_size, "sha256":sha(name)}
        records[case] = {"original_mapped_notes":len(old_cache), "final_mapped_notes":int(unchanged),
                         "joint_choice":"no publication" if unchanged else "derive after removal", "outputs":rows}
    return records


def observed(work, file, provider):
    result = P["observe"](work, file, provider)
    if provider.is_relative_to(work):
        result["inflate_and_zlibVersion_provider"] = "$PREFIX/lib/" + provider.name
    return result

def trace(work, native):
    """See which pure computation the unchanged command actually enters."""
    script = work / "branch.gdb"
    commands = ["set pagination off", "set disable-randomization off"]
    for fn, mark in [("JointSpelling_realize","REALIZE"), ("FixedSpelling_install","INSTALL")]:
        commands.extend(["break lp_elf__editor_" + fn, "commands", "silent", "echo " + mark + "\\n", "continue", "end"])
    script.write_text("\n".join([*commands, "run", ""]))
    outcomes = {}
    for label, source, wanted in [("unchanged", P["SOURCE"], set()), ("changed", work/"private.so", {"REALIZE","INSTALL"}),
                                   ("fallback", work/"legacy-source.so", {"REALIZE"})]:
        output = work / "trace-input.so"
        shutil.copyfile(source, output)
        p = cmd("gdb", "-nx", "-q", "--batch", "-x", script, "--args", native, "--shrink-rpath", output)
        marks = [s for s in p.stdout.splitlines() if s in {"REALIZE","INSTALL"}]
        assert "exited normally" in p.stdout and set(marks) == wanted
        outcomes[label] = marks
    return outcomes


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-nix-hook-") as tmp:
        w = Path(tmp)
        native = build(w)
        results = {"support":costs(native,w), "cases":benchmark(w,native)}
        print(json.dumps(trace(w,native) if sys.argv[1:] == ["--trace"] else results, indent=2))
