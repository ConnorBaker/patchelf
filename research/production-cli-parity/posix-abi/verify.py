"""Regenerate Lean's C prototypes and compile the two bridge versions against them."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("sdk", type=Path)
parser.add_argument("project", type=Path, help="built production lean/ directory")
args = parser.parse_args()
sdk, project = args.sdk.resolve(), args.project.resolve()
lean = sdk / "bin/lean"
sdk_version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "version 4.29.1" in sdk_version and "f72c35b3f637c8c6571d353742168ab66cc22c00" in sdk_version
baseline = "05a327935057912432532ccff5c06c4689bcccb1"
env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [project/".lake/build/lib/lean",
                                                            project/".lake/packages/Cli/.lake/build/lib/lean"]))}
def sha(data):
    return hashlib.sha256(data).hexdigest()
with tempfile.TemporaryDirectory(prefix="patchelf-c-abi-") as temporary:
    work = Path(temporary)
    declarations, records = [], {}
    for source in sorted((project/"Patchelf").rglob("*.lean")):
        symbols = re.findall(r'^@\[extern "(patchelf_\w+)"', source.read_text(), re.M)
        if not symbols:
            continue
        relative = source.relative_to(project)
        generated = work / (source.stem + ".c")
        built = project / ".lake/build/ir" / relative.with_suffix(".c")
        config = json.loads(built.with_suffix(".setup.json").read_text())
        # Retain Lake's package symbol names and resolve imports inside the
        # supplied project rather than the originating workstation paths.
        config["importArts"] = {}
        setup = work / "setup.json"
        setup.write_text(json.dumps(config))
        subprocess.run([lean, "-j1", "--setup", setup, "-DwarningAsError=true", "-c", generated, relative],
                       cwd=project, env=env, check=True)
        assert generated.read_bytes() == built.read_bytes(), relative
        lines = generated.read_text().splitlines()
        for symbol in symbols:
            prototype, = [line for line in lines if line.startswith("lean_object* "+symbol+"(")]
            calls = [line.strip() for line in lines if re.search(r'= '+symbol+r'\(', line)]
            assert calls
            declarations.append(prototype)
            records[symbol] = dict(source=str(relative), source_sha256=sha(source.read_bytes()),
                                   generated_c_sha256=sha(generated.read_bytes()),
                                   prototype=prototype, calls=calls)
    current = (project/"ffi/posix.c").read_bytes()
    exports = set(re.findall(rb'LEAN_EXPORT lean_obj_res (patchelf_\w+)\(', current))
    assert {name.encode() for name in records} == exports
    original = subprocess.check_output(["git","-C",project,"show",baseline+":lean/ffi/posix.c"])
    prefix = "#define _POSIX_C_SOURCE 200809L\n#include <lean/lean.h>\n"+"\n".join(declarations)+"\n"
    for tag, implementation in [("original",original),("corrected",current)]:
        checked = work/(tag+".c")
        checked.write_bytes(prefix.encode()+implementation)
        result = subprocess.run([os.environ.get("CC","cc"),"-std=c11","-Wall","-Wextra","-Werror",
                                 "-fsyntax-only","-I",sdk/"include",checked], capture_output=True,
                                env={**os.environ,"LC_ALL":"C"})
        if tag == "original":
            assert result.returncode != 0 and b"conflicting types for" in result.stderr
            assert b"patchelf_posix_access" in result.stderr
        else:
            assert result.returncode == 0, result.stderr
    print(json.dumps(dict(sdk=sdk_version, original_source=baseline, original_sha256=sha(original),
        corrected_sha256=sha(current), original_incompatible=True, corrected_compatible=True, fresh_c_equal_to_compiled_c=True,
        externs=records),indent=2))
