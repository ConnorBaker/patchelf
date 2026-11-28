"""Replay identity at the mixed operation and the effects of its later phases."""
import argparse
import os
from hashlib import sha256
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "theory/tests"))
from cached_retag import ENV, PACKAGE, observer

PATH = "/foo:/bar:/xxxxxxxxxxxxxxx"
INTERP = "/lib/ld-linux-aarch64.so.1"
SET = ["--set-interpreter", INTERP, "--set-rpath", PATH]
PRINT = ["--print-interpreter", "--print-rpath", "--print-needed"]
LINES = (INTERP + "\n" + PATH + "\nlibc.so.6\n").encode()
PREVIOUS = b"previous destination"


def call(tool, *args, cwd=None, env=None):
    return subprocess.run([tool, *args], capture_output=True, cwd=cwd, env=env)


def exercise(work, before, after, reference, original, trial):
    once = work / "once"
    assert call(before, *SET, "--output", once, original).returncode == 0
    assert sha256(once.read_bytes()).hexdigest() == "f73fcb26dbf934639959d6a086c53d5223afd18dc6425b44dfe973dca9cff25b"
    first, second = work / "path-only", work / "adjacent"
    assert call(before, "--set-rpath", PATH, "--output", first, original).returncode == 0
    runpy.run_path(str(Path(__file__).with_name("interpreter-after-pool.py")))["after_pool"](first, second)
    assert second.stat().st_size == 8975
    for initial in (once, second):
        for tool in (before, after, reference):
            ok = tool != before
            for printed in (False, True):
                for to_file in (False, True):
                    src, dest, alias = [work / n for n in ("src", "dest", "alias")]
                    alias.unlink(missing_ok=True)
                    raw = initial.read_bytes()
                    src.write_bytes(raw)
                    dest.write_bytes(PREVIOUS)
                    target = dest if to_file else src
                    os.link(target, alias)
                    os.utime(target, ns=(1_600_000_000_000_000_000,) * 2)
                    st = target.stat()
                    out = call(tool, *(PRINT if printed else []), *SET, *(["--output", dest] if to_file else []), src)
                    assert out.returncode == int(not ok), out
                    assert out.stdout == ((LINES if ok else (INTERP + "\n").encode()) if printed else b""), out
                    assert alias.stat().st_ino == target.stat().st_ino == st.st_ino
                    assert (target.stat().st_mtime_ns != st.st_mtime_ns) == (ok and to_file)
                    assert alias.read_bytes() == (PREVIOUS if not ok and to_file else raw)
            print(initial.name, tool.name, "status", int(not ok), "quiet/printed, in-place/destination")

    if trial:
        audit = work / "Original.lean"
        original_code = subprocess.check_output(["git", "-C", ROOT, "show",
            "61bba2915:theory/ElfTheory/FirstPath.lean"], text=True)
        old = original_code.split("def original?", 1)[1].split("/-- The old DYNAMIC", 1)[0]
        current = (trial/"theory/ElfTheory/FirstPath.lean").read_text()
        code = "def originalBefore?" + old + """theorem unchanged (src name : ByteArray) :
    original? src name = originalBefore? src name := by
  simp [original?,originalBefore?,firstPool?,Option.bind_assoc]

"""
        audit.write_text(current.replace("def Plan.Matches", code + "def Plan.Matches"))
        subprocess.run(["lake","env","lean","-DwarningAsError=true",audit],cwd=trial/"theory",check=True)
        audit.write_text("""import ElfTheory.PairExtent
def main (args : List String) : IO Unit := do
  for file in args do
    let raw ← IO.FS.readBinFile file
    let set := fun extra => ElfPairExtent.edit? raw "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8 "/lib/ld-linux-aarch64.so.1".toUTF8 extra
    unless set [⟨0x4003a8,1⟩] == some raw && (set [⟨0,1⟩]).isNone do
      throw (IO.userError "original subscriber acquisition")
""")
        subprocess.run(["lake","env","lean","-DwarningAsError=true","--run",audit,once,second],
                       cwd=trial/"theory",check=True)
    raw = once.read_bytes()
    ph, = struct.unpack_from("<I", raw, 28)
    stride, count = struct.unpack_from("<HH", raw, 42)
    headers = [(ph + i*stride, struct.unpack_from("<8I", raw, ph + i*stride)) for i in range(count)]
    (at, interp), = [(i, row) for i, row in headers if row[0] == 3]
    assert raw[interp[1]+interp[4]-2:interp[1]+interp[4]] == b"1\0"
    bad = bytearray(raw)
    struct.pack_into("<I", bad, at+16, interp[4]-1)
    (_, dynamic), = [(i, row) for i, row in headers if row[0] == 2]
    rpath = bytearray(raw)
    word, = [i for i in range(dynamic[1],dynamic[1]+dynamic[4],8) if struct.unpack_from("<I",raw,i)[0] == 29]
    struct.pack_into("<I", rpath, word, 15)
    for name, data in (("kernel", bad), ("mode", rpath)):
        src = work / name
        src.write_bytes(data)
        assert call(after, *PRINT, src).stdout == LINES
        result = call(after, *PRINT, *SET, src)
        assert result.returncode == 1 and result.stdout == (INTERP + "\n").encode()
        assert src.read_bytes() == data
        oracle = work / "neighbor-oracle"
        r = call(reference, *PRINT, *SET, "--output", oracle, src)
        assert r.returncode == 0 and r.stdout == LINES
        assert (oracle.read_bytes() == data) == (name == "kernel")
    for tool in (after, reference):
        dest = work / "successor"
        dest.write_bytes(PREVIOUS)
        r = call(tool, *PRINT, *SET, "--replace-needed", "libc.so.6", "libc-vendored.so.6", "--output", dest, once)
        assert r.stdout == LINES
        if tool == after:
            assert r.returncode == 1 and dest.read_bytes() == PREVIOUS and b"replacement" in r.stderr
        else:
            assert r.returncode == 0 and call(tool, "--print-needed", dest).stdout == b"libc-vendored.so.6\n"


def other_setters(work, after, reference):
    runpy.run_path(str(PACKAGE))["package"](work)
    marked, out = work / "cached.so", work / "final.so"
    plain = work / "package.so"
    assert call(reference, "--build-resolution-cache", "--output", marked, plain, cwd=work).returncode == 0
    reader = observer(work)
    def observe(file):
        result = call(reader, file, cwd=work, env=ENV | {"LD_LIBRARY_PATH":"B"})
        assert result.returncode == 0
        return result.stdout.splitlines()
    packet, live = observe(marked)
    assert packet.startswith(b"cache ") and live == b"provider 79"
    for tool in (after, reference):
        for force in ([], ["--force-rpath"]):
            r = call(tool, "--print-rpath", *force, "--set-rpath", "A", "--output", out, marked, cwd=work)
            assert r.returncode == 0 and r.stdout == b"A\n"
            assert (out.read_bytes() == marked.read_bytes()) == (not force)
            assert observe(out) == [packet, b"provider 31" if force else live]
        provider = work / "A/libchoice.so"
        same = call(tool, "--print-soname", "--set-soname", "libchoice.so", "--output", out, provider)
        assert same.returncode == 0 and same.stdout == b"libchoice.so\n" and out.read_bytes() == provider.read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--trial", type=Path, help="built patched source for strict original-law and subscriber replays")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-fixed-request-") as name:
        work = Path(name)
        a, b, u = [p.resolve() for p in (args.before, args.after, args.reference)]
        exercise(work, a, b, u, ROOT/"tests/no-rpath-prebuild/no-rpath-mipsel", args.trial.resolve() if args.trial else None)
        other_setters(work, b, u)
