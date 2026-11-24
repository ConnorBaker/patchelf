"""Rebuild both linked packages in a temporary directory and reread all outputs."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser()
for argument in ["upstream", "editor", "scanner", "lean_lib", "zlib"]:
    args.add_argument(argument, type=lambda p: Path(p).resolve())
a = args.parse_args()
old_lib = a.zlib / "lib"
key = a.zlib.name.split("-", 1)[0]
absent = "11111111111111111111111111111111-absent"
new_path = "$ORIGIN/relocated"

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH=f"{work}:{a.lean_lib}")
    env.pop("LD_LIBRARY_PATH", None)
    env.pop("LD_PRELOAD", None)

    def run(*command):
        return subprocess.check_output(command, cwd=work, env=env, text=True).strip()

    for filename in ("Reback.lean", "Probe.lean"):
        shutil.copy(here.parent / filename, work)
    run("lean", "-DwarningAsError=true", "-o", "Reback.olean", "Reback.lean")
    run("cc", "-O2", here / "consumer.c", "-o", "consumer", "-ldl")
    (work / "relocated").mkdir()
    (work / "z.c").write_text('const char *zlibVersion(void){return "relocated-61";}\n')
    run("cc", "-fuse-ld=bfd", "-shared", "-fPIC", "-Wl,-soname,libz.so.1",
        "z.c", "-o", "relocated/libz.so.1")

    def inspect(label, target, moved, expected_hit, tag=None):
        refs = run(a.scanner, target, a.zlib.name, absent).splitlines()
        assert refs == ([key] if expected_hit else []), (label, refs)
        offsets = [m.start() for m in re.finditer(key.encode(), (work / target).read_bytes())]
        assert bool(offsets) == expected_hit
        path = run(a.upstream, "--print-rpath", target)
        assert path == (new_path if moved else str(old_lib))
        needed = run(a.upstream, "--print-needed", target).splitlines()
        assert needed == ((["libm.so.6"] if tag == "needed" else []) + ["libz.so.1"])
        assert run(a.upstream, "--print-soname", target) == ("probe" if tag == "soname" else "")
        result, provider = run("./consumer", work / target).splitlines()
        expected_dir = work / "relocated" if moved else old_lib
        assert Path(provider).resolve() == (expected_dir / "libz.so.1").resolve()
        assert (result == "relocated-61") == moved
        print(f"{shape} {label:28} {','.join(map(str, offsets)) or '-':20} {result}")

    def edit(editor, src, dest, *opts):
        run(editor, *opts, "--output", dest, src)

    for shape in ["small", "padded"]:
        cc_options = ["-DPAD"] if shape == "padded" else []
        run("cc", "-shared", "-fPIC", "-O2", "-fuse-ld=bfd",
            f"-Wl,--build-id=none,-rpath,{old_lib}", *cc_options,
            here / "package.c", f"-L{old_lib}", "-l:libz.so.1", "-o", "src.so")
        inspect("original", "src.so", False, True)
        path_op = ["--set-rpath", new_path]
        flag = "--no-clobber-old-sections"
        for tag, option, name in [("soname", "--set-soname", "probe"),
                                  ("needed", "--add-needed", "libm.so.6")]:
            op = [option, name]
            for route in ["flagged", "reback"]:
                first, final = "first.so", "final.so"
                if route == "reback":
                    run("lean", "--run", "Probe.lean", tag, "src.so", first, name)
                    edit(a.editor, first, final, *path_op)
                else:
                    edit(a.upstream, "src.so", first, flag, *op)
                    edit(a.upstream, first, final, flag, *path_op)
                inspect(f"{tag} {route} first", first, False, True, tag)
                hit = route == "flagged" or tag == "needed" or shape == "small"
                inspect(f"{tag} {route} then path", final, True, hit, tag)
            edit(a.upstream, "src.so", "joint.so", flag, *op, *path_op)
            inspect(f"{tag} flagged joint", "joint.so", True, tag == "soname", tag)

        edit(a.editor, "src.so", "first.so", "--set-soname", "probe")
        inspect("ordinary soname first", "first.so", False, True, "soname")
        edit(a.editor, "first.so", "final.so", *path_op)
        inspect("ordinary soname then path", "final.so", True, False, "soname")
        edit(a.editor, "src.so", "path.so", *path_op)
        inspect("ordinary path first", "path.so", True, False)
        run("lean", "--run", "Probe.lean", "needed", "path.so", "ordered.so", "libm.so.6")
        inspect("path then reback needed", "ordered.so", True, False, "needed")
