"""Rebuild the POSIX public proof and certify numeric transport on its running packages."""
from argparse import Namespace
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import subprocess
import time
import tempfile

HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def ablate(stage, env):
    source = (HERE / "Numeric.lean").read_text().replace("namespace Numeric", "namespace Numeric\nset_option pp.maxSteps 12")
    disk = "@[cbv_opaque] private def disk"
    no_disk = source.replace(disk, "private def disk")
    rule = "@[local cbv_eval] "
    redundant = "attribute [local cbv_opaque] format Format.read\n"
    for name, program, passes in (("Matched", source, True), ("NoDisk", no_disk, False),
                                 ("NoRules", source.replace(rule, ""), False),
                                 ("Neither", no_disk.replace(rule, ""), False),
                                 ("ExtraOpacity", source.replace(disk, redundant + disk), True)):
        file = stage / (name + ".lean")
        file.write_text(program)
        start = time.monotonic()
        result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", file.name],
                                cwd=stage, env=env, capture_output=True, timeout=12)
        assert (result.returncode == 0) == passes
        if not passes:
            assert b"unsolved goals" in result.stdout + result.stderr
        print(f"{name} exit {result.returncode}, wall {time.monotonic()-start:.2f}s")


def check(stage):
    public = load("fit_publication", HERE.parent / "replay.py")
    packages = load("fit_packages", HERE.parents[2] / "check.py")
    public.main(stage, Namespace(product=None, posix=True,
                                batteries=Path.home() / "Packages/mathlib4/.lake/packages/batteries"))
    product = stage / "editor"
    binary = product / ".lake/build/bin/patchelf"
    env = os.environ | {"LEAN_PATH": str(stage) + ":" + str(product / ".lake/build/lib/lean")}
    for module in ("Numeric", "NumericCertificate", "NumericCheck", "NumericAudit"):
        shutil.copyfile(HERE / (module + ".lean"), stage / (module + ".lean"))
        public.run("lean", "-j1", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean",
                   cwd=stage, env=env)
    public.run("leanchecker", "--fresh", "NumericAudit", cwd=stage, env=env)
    ablate(stage, env)
    install = stage / "moved"
    # GNU excludes the undefined import from this file's hash chains. Give its
    # valid interior string a different definition in both providers.
    changed = bytearray((install / "leading.so").read_bytes())
    assert struct.unpack_from("<I", changed, 464) == (7,)
    struct.pack_into("<I", changed, 464, 8)
    (install / "suffix.so").write_bytes(changed)
    for directory, orig, suffix in (("original-long-provider",17,41), ("new",29,43)):
        folder = install / directory
        (folder / "provider.c").write_text(f"int answer(void){{return {orig};}}\nint nswer(void){{return {suffix};}}\n")
        packages.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none,-soname,libfit.so",
                      "provider.c","-o","libfit.so"], folder)
    public.run("objcopy", "--strip-debug", install / "leading.so", install / "stripped.so")
    for name, before, after, seen, sub in (("leading",17,29,36,"new"), ("directory",17,29,111,"other"),
                                          ("suffix",41,43,36,"new"), ("stripped",17,29,36,"new")):
        file = install / (name + ".so")
        assert packages.guest(file) == (before,seen)
        result = public.run("lean", "-j1", "--run", "NumericCheck.lean", "--set-rpath", "$ORIGIN/" + sub, file,
                            cwd=stage, env=env, capture_output=True)
        assert result.stdout == (b"[false, false, false]\n" if name == "stripped" else b"[true, true, false]\n")
        out = install / "numeric-output.so"
        edited = public.run(binary, "--print-rpath", "--set-rpath", "$ORIGIN/" + sub,
                            "--output", out, file, capture_output=True)
        assert edited.stdout == (packages.OLD + "\n").encode() and not edited.stderr
        assert packages.guest(out) == (after,seen)
        print(f"{name} permissions {result.stdout.decode().strip()}, glibc calls {before}/{after}, original byte {seen}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-operand-frame-") as work:
        check(Path(work))
