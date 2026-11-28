"""Compare the Nix hook with a separate relocation of an installed private library."""
from pathlib import Path
import json
import os
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIXED = HERE.parent / "fixed"
sys.path[:0] = [str(FIXED), str(HERE.parent)]
from replay import upstream, UPSTREAM
from compare import SDK, RELEASE
from native import sha, EDITOR

SOURCE = Path("/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16")
ALTERNATE = Path("/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1")
KIT = ROOT / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d"
PIN = "4ec9d783c9815fecd41a7ec380094aeaba546a62"
OLD, NEW, RUNPATH = "libz.so.1", "pkgz.so.1", "$ORIGIN/lib"
ARGS = ["--replace-needed", OLD, NEW, "--set-rpath", RUNPATH]
PROBE = """import JointSpelling
def main (args : List String) : IO Unit := do
  let [action, src, dst, old, newName, path] := args | throw (IO.userError "expected action, input, output, names, path")
  let original ← IO.FS.readBinFile src
  let out ← if action == "copy" then pure original else
    IO.ofExcept (JointSpelling.derive original old.toUTF8 newName.toUTF8 path.toUTF8)
  IO.FS.writeBinFile dst out
"""
ENV = {"PATH": os.defpath, "LC_ALL": "C"}


def cmd(*args, cwd=None, env=ENV, check=True):
    return sp.run(args, cwd=cwd, env=env, check=check, text=True, capture_output=True, timeout=120)


def fields(file):
    dynamic = cmd("readelf", "-Wd", file).stdout
    version = cmd("readelf", "-WV", file).stdout
    return {"needed": re.findall(r"\(NEEDED\).*?\[([^\]]+)\]", dynamic),
            "runpath": re.findall(r"\(RUNPATH\).*?\[([^\]]+)\]", dynamic),
            "soname": re.findall(r"\(SONAME\).*?\[([^\]]+)\]", dynamic),
            "version_needs": re.findall(r"(?:File|Name): (\S+)", version.split("Version needs section")[1]),
            "cache_section": ".note.nixos.ldcache" in cmd("readelf", "-WS", file).stdout}


def pixel_reader(work):
    (work / "notes.h").write_text(runpy.run_path(str(ROOT / "editor/tests/resolution_note.py"))["NOTES"])
    cmd("cc", "-O2", "-I", work, KIT / "png-reader.c", "-ldl", "-o", work / "reader")
    (work / "pixel").write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                               "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))


def observe(work, file, provider, symbol="inflate", loader=(), versions=()):
    p = cmd(*loader, work / "reader", file, work / "pixel", env=ENV | {"LD_DEBUG": "bindings"})
    lines = p.stdout.splitlines()
    found = Path(next(x[9:] for x in lines if x.startswith("provider ")))
    for signature in [f"`{symbol}'", *(f"`{n}' [{v}]" for n,v in versions)]:
        bindings = [s.split(" [0] to ")[1].split(" [0]:")[0] for s in p.stderr.splitlines()
                    if "binding file " + str(file) + " [0] to " in s and "normal symbol " + signature in s]
        assert len(bindings) == 1 and Path(bindings[0]).samefile(provider)
    assert found.samefile(provider)
    assert "pixel 112233ff" in lines and not any(x.startswith("cache ") for x in lines)
    identity = "$PREFIX/lib/" + provider.name if provider.is_relative_to(work) else str(provider.resolve())
    return {f"{symbol}_and_zlibVersion_provider": identity, "zlib": next(x[5:] for x in lines if x.startswith("zlib ")),
            "rgba": "112233ff", "mapped_cache": False}


def check(work):
    original = work / "original.so"
    shutil.copyfile(SOURCE, original)
    assert sha(original) == "50cbb5f61ae933e02f53fef3f5135171cda9b134c7074a6635acf537e94ffdbf"
    assert sha(EDITOR) == "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
    before = fields(original)
    assert len(before["runpath"]) == 1 and before["needed"][0] == OLD and not before["cache_section"]
    old_provider = Path(before["runpath"][0].split(":")[0]) / OLD
    pixel_reader(work)
    tools = {"selected": EDITOR, "upstream": upstream(work)}
    baseline = observe(work, original, old_provider)
    assert baseline["zlib"] == "1.3.2"
    hook = {}
    for label, binary in tools.items():
        file = work / (label + "-hook.so")
        shutil.copyfile(original, file)
        cmd(binary, "--shrink-rpath", file)
        hook[label] = sha(file)
        assert hook[label] == sha(original)
        assert fields(file) == before and observe(work, file, old_provider) == baseline
    env = ENV | {"PATH": str(SDK) + ":" + os.defpath, "LEAN_PATH": os.pathsep.join(map(str, [
        work, ROOT / "editor/.lake/build/lib/lean", ROOT / "editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    modules = {}
    for source in [FIXED / "FixedSpelling.lean", HERE / "JointSpelling.lean"]:
        copy = work / source.name
        copy.write_bytes(sp.check_output(["git", "-C", ROOT, "show", PIN + ":" + str(source.relative_to(ROOT))]))
        modules[source.stem] = sha(copy)
        cmd("lean", "-DwarningAsError=true", "-o", copy.with_suffix(".olean").name, copy.name, cwd=work, env=env)
    (work / "Probe.lean").write_text(PROBE)
    expected = before | {"needed": [NEW, *before["needed"][1:]], "runpath": [RUNPATH],
                         "version_needs": [NEW if s == OLD else s for s in before["version_needs"]]}
    assert OLD in before["version_needs"] and "ZLIB_1.2.3.4" in before["version_needs"]
    rows = {}
    for label in ["joint", *tools]:
        prefix = work / "prefix"
        (prefix / "lib").mkdir(parents=True)
        output = prefix / "libpng.so"
        shutil.copyfile(ALTERNATE, prefix / "lib" / NEW)
        if label == "joint":
            for action in ["copy", "derive"]:
                p = cmd("/usr/bin/time", "-f", "%e seconds, %M KiB maximum RSS", "lean", "-DwarningAsError=true",
                        "--run", "Probe.lean", action, original, output, OLD, NEW, RUNPATH, cwd=work, env=env)
                print(action, p.stderr.strip(), file=sys.stderr)
                if action == "copy":
                    assert sha(output) == sha(original)
                    output.unlink()
        else:
            cmd(tools[label], *ARGS, "--output", output, original)
        assert fields(output) == expected
        first = observe(work, output, prefix / "lib" / NEW)
        assert first["zlib"] == "1.3.1"
        moved = work / (label + "-moved")
        prefix.rename(moved)
        assert observe(work, moved / output.name, moved / "lib" / NEW) == first
        (moved / "lib" / NEW).rename(moved / "withdrawn")
        missing = cmd(work / "reader", moved / output.name, work / "pixel", check=False)
        assert missing.returncode == 3 and NEW in missing.stderr and "cannot open shared object file" in missing.stderr
        old_hash = old_provider.parts[3][:32].encode()
        assert old_hash in original.read_bytes() and old_hash not in (moved / output.name).read_bytes()
        rows[label] = {"bytes": (moved / output.name).stat().st_size, "sha256": sha(moved / output.name),
                       "original_store_hash_present": False,
                       "before_and_after_move": first, "withdrawn_reader_status": missing.returncode}
    assert sha(SOURCE) == sha(original)
    return {"source": str(SOURCE), "source_sha256": sha(original), "source_bytes": original.stat().st_size,
            "alternate": str(ALTERNATE), "alternate_sha256": sha(ALTERNATE), "selected": RELEASE,
            "selected_sha256": sha(EDITOR), "upstream": UPSTREAM, "lean_sources": modules,
            "original": before, "original_process": baseline, "actual_hook_argv": ["--shrink-rpath", "$FILE"],
            "actual_hook_output_sha256": hook, "private_deployment_argv": ARGS,
            "deployed_observations": expected, "files": rows}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-nix-png-") as scratch:
        print(json.dumps(check(Path(scratch)), indent=2))
