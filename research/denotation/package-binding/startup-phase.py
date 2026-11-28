"""Compare the requester-version read against GNU AArch64 at its actual dlopen bias."""
import argparse
import ctypes
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CASE = runpy.run_path(str(HERE / "startup-version.py"))


def guest(file, mode, pointer):
    handle = ctypes.CDLL(file, mode=mode)
    link_map = ctypes.POINTER(ctypes.c_size_t)()
    info = ctypes.CDLL(None).dlinfo
    info.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    assert info(handle._handle, 2, ctypes.byref(link_map)) == 0
    bias = link_map[0]
    word = lambda addr: ctypes.c_uint16.from_address(bias + addr + 2).value
    anchor = {61: "VERS_1", 99: "VERS_2"}[handle.second_need()]
    api = {35: "VERS_1", 88: "VERS_2"}[handle.answer()]
    print(file, bias, pointer, word(CASE["ROOT"]), word(pointer), anchor, api)


def check(args, work):
    seed, _ = CASE["CASE"]["prepare"](work)
    rows = []
    for name, hit in [("overlap", True), ("neighbor", False), ("separate", True), ("gained", False), ("writes15", True)]:
        raw = CASE["source"](seed, hit)
        if name == "writes15":
            CASE["CASE"]["put"](raw, 0x460+16, 15<<48)
        elif name == "separate":
            raw = CASE["separate"](raw)
        elif name == "gained":
            raw = CASE["gained"](seed)
        src, out = work/name, work/(name+".out")
        src.write_bytes(raw)
        result = subprocess.check_output([args.editor, "--print-rpath", "--set-rpath", "$ORIGIN/new", "--output", out, src])
        assert result == b"$ORIGIN/old\n"
        paths = [src, out]
        if name != "separate":
            exchanged = work/(name+".exchange")
            exchanged.write_bytes(CASE["exchange_labels"](raw))
            paths.append(exchanged)
        for obj in paths:
            b = obj.read_bytes()
            get = CASE["CASE"]["get"]
            table = get(b, 64+2*56+8)
            assert get(b, table+14*16) == 0x6ffffff0
            pointer = get(b, table+14*16+8)
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                rows.append(subprocess.check_output([sys.executable, "-B", __file__, "guest", obj, str(mode), str(pointer)],
                            text=True, env={k:v for k,v in os.environ.items() if not k.startswith("LD_")}))
    (work/"cases").write_text("".join(rows))
    paths = [work, ROOT/"theory/.lake/build/lib/lean", ROOT/"editor/.lake/build/lib/lean",
             args.mathlib/".lake/build/lib/lean", *args.mathlib.glob(".lake/packages/*/.lake/build/lib/lean")]
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, paths))}
    finite = ROOT/"research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean"
    for src in [finite, HERE.parent/"PackageBinding.lean", HERE/"ElfInput.lean", HERE/"StartupVersion.lean", HERE/"GnuLookup.lean"]:
        shutil.copyfile(src, work/src.name)
        subprocess.run([args.lean, "-o", src.stem+".olean", src.name], env=env, cwd=work, check=True)
    subprocess.run([args.lean, "-DwarningAsError=true", "--run", HERE/"ReadStartupVersion.lean", work/"cases"],
                   env=env, cwd=work, check=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["guest"]:
        guest(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    else:
        options = argparse.ArgumentParser(description=__doc__)
        options.add_argument("editor", type=lambda s: Path(s).resolve())
        options.add_argument("--lean", type=lambda s: Path(s).resolve(), required=True)
        options.add_argument("--mathlib", type=lambda s: Path(s).resolve(), default=ROOT.parent/"mathlib4")
        with TemporaryDirectory(prefix="elf-phase-version-") as temp:
            check(options.parse_args(), Path(temp))
