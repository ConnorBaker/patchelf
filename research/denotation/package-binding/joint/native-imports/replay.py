"""Price the same ordinary SHRINK entry with separate modules and lexical access."""
from pathlib import Path
import hashlib
import io
import json
import os
import runpy
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

from compose import compose

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
RESEARCH = "7a5735b2c508a2faf5f23a4ec2b3f633e3784fcb"
RELEASE = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
SUITE = Path("research/denotation/package-binding")
GEN = "research/compact-editor/shared-path-inventory/ordered-resident/packages.py"


def archive(w, rev, *paths):
    raw = sp.check_output(["git", "-C", ROOT, "archive", rev, *paths])
    with tarfile.open(fileobj=io.BytesIO(raw)) as a:
        a.extractall(w, filter="data")


def build(editor, env):
    sp.run(["lake", "build", "patchelf"], cwd=editor, env=env, check=True, stdout=sys.stderr)
    return editor / ".lake/build/bin/patchelf"


def size(file):
    with file.open("rb") as stream:
        return {"bytes": file.stat().st_size, "sha256": hashlib.file_digest(stream, "sha256").hexdigest()}


def modes(w, env, editor):
    env = dict(env, LEAN_PATH=os.pathsep.join((str(editor / ".lake/build/lib/lean"),
                   str(ROOT / "editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"))))
    probes = [
        ("import Editor.Dynamic\nmeta import Batteries.Tactic.OpenPrivate", "cannot use `meta import` without `module`"),
        ("module\npublic import Editor.Dynamic\nmeta import Batteries.Tactic.OpenPrivate", "cannot import non-`module` Editor.Dynamic"),
        ("import all Editor.Dynamic", "cannot use `import all` without `module`"),
        ("module\nimport all Editor.Dynamic", "cannot import non-`module` Editor.Dynamic"),
    ]
    for src, expected in probes:
        probe = w / "Probe.lean"
        probe.write_text(src + "\n")
        result = sp.run(["lean", probe.name], cwd=w, env=env, capture_output=True, text=True)
        assert result.returncode == 1 and expected in result.stdout, result


def trace(file, exe, hits):
    adv = ["-ex", "finish", "-ex", 'printf "RETURN_TAG %u\\n", *(unsigned char *)($x0+7)', "-ex", "continue"] if hits else []
    result = sp.run(["gdb", "-nx", "-q", "--batch", "-ex", "set debuginfod enabled off", "-ex",
                     "break lp_elf__editor_JointSpelling_realize", "-ex", "run", *adv,
                     "--args", exe, "--shrink-rpath", file], capture_output=True, text=True, check=True)
    assert ("hit Breakpoint" in result.stdout) == hits and "exited normally" in result.stdout, result.stdout
    if hits:
        assert "RETURN_TAG 1\n" in result.stdout, result.stdout


def check(w):
    frozen = w / "frozen"
    archive(frozen, RESEARCH, SUITE, GEN)
    joint = frozen / SUITE / "joint"
    hooks = runpy.run_path(str(joint / "nix-shrink.py"))
    p = hooks["P"]
    env = dict(os.environ, PATH=str(hooks["SDK"]) + ":" + os.defpath)
    expected = json.loads((joint / "nix-shrink.json").read_text())
    build_scope = hooks["build"].__globals__
    build_scope["R"], build_scope["HERE"], p["FIXED"] = ROOT, ROOT / SUITE / "joint", ROOT / SUITE / "fixed"
    assert (build_scope["HERE"] / "nix-shrink.patch").read_bytes() == (joint / "nix-shrink.patch").read_bytes()
    big_root = w / "separate"
    big_root.mkdir()
    separate = hooks["build"](big_root)
    assert size(separate)["sha256"] == expected["support"]["native_sha256"]
    baseline = ROOT / "editor/.lake/build/bin/patchelf"
    lexical_root = w / "lexical"
    archive(lexical_root, RELEASE, "editor")
    editor = lexical_root / "editor"
    sp.run(["patch", "--silent", "Main.lean", joint / "nix-shrink.patch"], cwd=editor, check=True)
    compose(editor, joint.parent / "fixed/FixedSpelling.lean", joint / "JointSpelling.lean")
    lexical = build(editor, env)
    modes(w, env, editor)
    control = w / "control"
    # Keep the original entry while making all three extra Lake targets available.
    shutil.copytree(big_root / "editor", control, ignore=shutil.ignore_patterns(".lake"))
    main = control / "Main.lean"
    main.write_bytes(sp.check_output(["git", "-C", ROOT, "show", RELEASE + ":editor/Main.lean"]))
    control_bin = build(control, env)
    assert size(control_bin) == size(baseline)
    globs = size(control_bin)
    main.write_text("import Batteries.Tactic.OpenPrivate\n" + main.read_text())
    control_bin = build(control, env)
    sizes = {"original": size(baseline), "extra_globs": globs, "unused_tactic_import": size(control_bin),
             "separate": size(separate), "lexical": size(lexical)}
    for label, exe in (("separate", separate), ("lexical", lexical)):
        stripped = w / ("stripped-" + label)
        sp.run(["strip", "-s", "-o", stripped, exe], check=True)
        sizes[label + "_stripped"] = size(stripped)
    assert sizes["lexical"]["bytes"] < sizes["separate"]["bytes"] // 10
    module_objects = [Path(s.strip('"')).relative_to(editor / ".lake/build/ir") for s in
                      lexical.with_suffix(".rsp").read_text().splitlines() if s.endswith('.c.o.export"')]
    sources = sum(len((editor / str(f).removesuffix(".c.o.export")).with_suffix(".lean").read_bytes().splitlines())
                  for f in module_objects)
    assert sources == 4349 and len(module_objects) == 18
    assert "OpenPrivate" not in lexical.with_suffix(".rsp").read_text()
    assert "OpenPrivate" in control_bin.with_suffix(".rsp").read_text()
    # The original test pins both Nix inputs, the reader, and the PNG pixel.
    kit = ROOT / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d"
    (w / "notes.h").write_text(runpy.run_path(str(ROOT / "editor/tests/resolution_note.py"))["NOTES"])
    sp.run(["cc", "-O2", "-I", w, kit / "png-reader.c", "-ldl", "-o", w / "reader"], check=True)
    (w / "pixel").write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                           "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    old_dir = Path(p["fields"](p["SOURCE"])["runpath"][0].split(":")[0])
    seen = {}
    for label in ("obsolete", "private"):
        case = expected["cases"][label]
        original = w / (label + ".so")
        sp.run([baseline, "--set-rpath", case["before_path"], "--output", original, p["SOURCE"]], check=True)
        assert size(original)["sha256"] == case["source_sha256"]
        for variant, exe in (("separate", separate), ("lexical", lexical)):
            directory = w / (label + "-" + variant)
            (directory / "lib").mkdir(parents=True)
            target = directory / "libpng.so"
            shutil.copyfile(original, target)
            shutil.copyfile(p["ALTERNATE"], directory / "lib" / p["OLD"])
            if variant == "lexical":
                trace(target, exe, True)
            else:
                sp.run([exe, "--shrink-rpath", target], check=True)
            assert size(target)["sha256"] == case["outputs"]["joint"]["sha256"]
            moved = directory.with_name(directory.name + "-moved")
            directory.rename(moved)
            provider = (moved / "lib" if label == "private" else old_dir) / p["OLD"]
            actual = p["observe"](w, moved / target.name, provider)
            assert actual["rgba"] == "112233ff" and actual["zlib"] == case["process_original_output_and_moved"]["zlib"]
            seen[label] = {"output": size(moved / target.name), "zlib": actual["zlib"], "pixel": actual["rgba"]}
    same = w / "original.so"
    shutil.copyfile(p["SOURCE"], same)
    trace(same, lexical, False)
    assert size(same) == size(p["SOURCE"])
    return {"sdk": sp.check_output(["lean", "--version"], env=env, text=True).strip(), "builds": sizes,
            "linked_project_lean_lines": sources, "observed": seen}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-module-cost-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2))
