"""Reopen the stock MIPS singleton and pair, the enrolled-byte neighbor and the shared NOTE."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
fixtures = runpy.run_path(str(HERE / "section-role.py"))
ROOT = fixtures["ROOT"]


def run(work, *argv, status=0, env=None):
    result = subprocess.run(argv, cwd=work, capture_output=True, env=env)
    assert result.returncode == status, (argv, result.returncode, result.stdout, result.stderr)
    return result.stdout


def replay(work, tools):
    libraries = [work, ROOT / "editor/proofs/.lake/packages/batteries/.lake/build/lib/lean",
                 ROOT / "theory/.lake/build/lib/lean", ROOT / "editor/.lake/build/lib/lean"]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, libraries))}
    for source in [ROOT / "research/production-resolution-cache/IntervalAssignments.lean", HERE / "ResidentRoles.lean"]:
        shutil.copyfile(source, work / source.name)
        run(work, tools.lean, "-DwarningAsError=true", "-o", source.stem + ".olean", source.name, env=env)
    alias = work / "shared-note"
    alias.write_bytes(fixtures["source"]())
    reference = tools.upstream
    if reference is None:
        sys.path.insert(0, str(ROOT / "theory/tests"))
        from needed_version import upstream
        (work / "reference").mkdir()
        reference = upstream(work / "reference")
    for arch in ["mips", "mipsel"]:
        src = ROOT / "tests/no-rpath-prebuild" / ("no-rpath-" + arch)
        pair, single = work / (arch + "-pair"), work / (arch + "-single")
        run(work, tools.lean, "-DwarningAsError=true", "--run", HERE / "ResidentRoleCheck.lean",
            src, pair, single, alias if arch == "mipsel" else "-", env=env)
        for dest, flags in [(pair, ["--set-interpreter", "/new/ld.so.1"]), (single, [])]:
            broad = work / "comparison"
            run(work, tools.broader, *flags, "--set-rpath", "6", "--output", broad, src)
            data = dest.read_bytes()
            assert data == broad.read_bytes() and len(data) == src.stat().st_size
            end = [648, 652] if arch == "mipsel" else [651, 655]
            assert [i for i, (a, b) in enumerate(zip(src.read_bytes(), data)) if a != b] == ([341,342,343] if flags else []) + end
            assert run(work, tools.broader, "--print-rpath", dest) == b"6\n"
            assert run(work, tools.broader, "--print-interpreter", dest) == (b"/new/" if flags else b"/lib/") + b"ld.so.1\n"
            run(work, tools.selected, *flags, "--set-rpath", "6", "--output", work / "declined", src, status=1)
            print(dest.name, len(data), hashlib.sha256(data).hexdigest())
        renamed = work / (arch + "-renamed")
        run(work, reference, "--replace-needed", "libc.so.6", "libc-priv.so.6", "--output", renamed, pair)
        names = run(work, reference, "--print-interpreter", "--print-rpath", "--print-needed", renamed)
        assert names.splitlines() == [b"/new/ld.so.1", b"6", b"libc-priv.so.6"]
    if tools.guest:
        src = ROOT / "tests/no-rpath-prebuild/no-rpath-mipsel"
        pair, renamed = (work / name for name in ("mipsel-pair", "mipsel-renamed"))
        guest = work / "guest"
        for sub in ["lib", "new"]:
            (guest / sub).mkdir(parents=True)
            (guest / sub / "ld.so.1").symlink_to(tools.guest / "ld.so.1")
        (work / "6").mkdir()
        provider = work / "6/libc.so.6"
        provider.symlink_to(tools.guest / "libc.so.6")
        private = work / "6/libc-priv.so.6"
        private.symlink_to(tools.guest / "libc.so.6")
        qemu = tools.guest / "qemu-mipsel"
        pair.chmod(0o755)
        renamed.chmod(0o755)
        run(work, qemu, "-L", guest, src, status=127)
        assert run(work, qemu, "-L", guest, "-E", "LD_LIBRARY_PATH=6", src).strip() == b"Hello world"
        assert b"libc.so.6 => 6/libc.so.6" in run(work, qemu, "-L", guest, guest / "new/ld.so.1", "--list", "./mipsel-pair")
        for env_args in [[], ["-E", "LD_BIND_NOW=1"]]:
            assert run(work, qemu, "-L", guest, *env_args, pair).strip() == b"Hello world"
            assert run(work, qemu, "-L", guest, *env_args, renamed).strip() == b"Hello world"
        private.unlink()
        for env_args in [[], ["-E", "LD_BIND_NOW=1"]]:
            run(work, qemu, "-L", guest, *env_args, renamed, status=127)
        provider.unlink()
        run(work, qemu, "-L", guest, pair, status=127)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--selected", type=Path, default=ROOT / "theory/.lake/build/bin/patchelf-theory")
    p.add_argument("--broader", type=Path, default=ROOT / "editor/.lake/build/bin/patchelf")
    p.add_argument("--upstream", type=Path, help="optional pinned 2b4b49d36 native")
    p.add_argument("--guest", type=Path, help="directory with qemu-mipsel, ld.so.1 and libc.so.6")
    with TemporaryDirectory(prefix="elf-resident-roles-") as tmp:
        replay(Path(tmp), p.parse_args())
