"""Run the selected SET, old map, and per-world map on the same linked provider."""
import ctypes
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve()
FIXTURE = HERE.parents[3] / "production-cli-parity/runtime-path-stop/version-symbol-association/export-reader.py"
OLD, NEW = b"$ORIGIN/old\n", b"$ORIGIN/new\n"


def entries(b, offset, count, fmt):
    return list(struct.iter_unpack(fmt, b[offset:offset + count * struct.calcsize(fmt)]))


def directories(b):
    word = lambda fmt, at: struct.unpack_from(fmt, b, at)[0]
    return (entries(b, word("<Q", 32), word("<H", 56), "<II6Q"),
            entries(b, word("<Q", 40), word("<H", 60), "<II4QII2Q"))


def versions(b):
    ph, sh = directories(b)
    dynamic, = (p for p in ph if p[0] == 2)
    va, = (v for tag, v in entries(b, dynamic[2], dynamic[5] // 16, "<QQ") if tag == 0x6ffffff0)
    declared, = (s for s in sh if s[1] == 0x6fffffff)
    named = b[declared[4]:declared[4] + declared[5]]
    mapped = []
    for page in [4096, 8192, 16384, 32768, 65536]:
        table = bytearray()
        for at in range(va, va + len(named)):
            p = next(p for p in reversed(ph) if p[0] == 1 and p[6] and p[3] // page <= at // page <= (p[3]+p[6]-1) // page)
            table.append(b[(p[2] // page) * page + at - (p[3] // page) * page])
        mapped.append(bytes(table))
    return named, mapped


def guest(provider, requester, name, lazy):
    translated = ctypes.CDLL(str(provider.resolve()))
    ld = ctypes.CDLL(None)
    ld.dlvsym.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    ld.dlvsym.restype = ctypes.c_void_p
    found = ld.dlvsym(translated._handle, name.encode(), b"V1")
    assert found and ctypes.CFUNCTYPE(ctypes.c_int)(found)() == 35
    assert not ld.dlvsym(translated._handle, name.encode(), b"V2")
    assert getattr(translated, name)() == 35
    client = ctypes.CDLL(str(requester.resolve()), mode=os.RTLD_LAZY if lazy else os.RTLD_NOW)
    assert client.call() == 35
    slot, = (int(row.split()[0], 16) for row in subprocess.check_output(["readelf", "-Wr", requester], text=True).splitlines()
             if "R_AARCH64_JUMP_SLOT" in row and name + "@V1" in row)
    linkmap = ctypes.c_void_p()
    assert ld.dlinfo(ctypes.c_void_p(client._handle), 2, ctypes.byref(linkmap)) == 0
    assert ctypes.c_void_p.from_address(ctypes.c_size_t.from_address(linkmap.value).value + slot).value == found


def run_guest(provider, requester, name, *, success=True):
    shutil.copyfile(provider, "provider.so")
    for lazy in [False, True] if success else [False]:
        env = {k:v for k,v in os.environ.items() if k not in {"LD_BIND_NOW", "LD_LIBRARY_PATH", "LD_PRELOAD"}}
        if not lazy:
            env["LD_BIND_NOW"] = "1"
        result = subprocess.run([sys.executable, HERE, "--guest", "provider.so", requester, name, str(int(lazy))],
                                capture_output=True, env=env)
        if success:
            assert result.returncode == 0, result.stderr
        else:
            assert result.returncode != 0 and b"undefined symbol: api" in result.stderr


def edit(tool, source, out, *args, success=True):
    out.write_bytes(b"SENTINEL")
    call = subprocess.run([tool, *args, "--output", out, source], capture_output=True)
    assert (call.returncode == 0) == success, (source, args, call.stderr)
    if not success:
        assert out.read_bytes() == b"SENTINEL"
    return call.stdout


def note_source(b, tail, copy=None):
    ph, sh = directories(b)
    note, = (s for s in sh if s[1] == 7)
    gnu, = (s for s in sh if s[1] == 0x6ffffff6)
    stack = next(i for i,p in enumerate(ph) if p[0] == 0x6474e551)
    size = gnu[3] - note[3] + tail
    if copy is None:
        copy = len(b) - 256
    held = bytearray(b)
    assert not any(held[copy:copy+size])
    held[copy:copy+size] = held[note[4]:note[4]+size]
    struct.pack_into("<II6Q", held, 64 + stack*56, 4, 4, copy, note[3], note[3], size, size, 4)
    return held, copy, note[4], size


def note_control(tool, src, client):
    for last in (0, 1):
        held, copy, origin, size = note_source(src.read_bytes(), last)
        source, out = Path("note-held"), Path("note-result")
        source.write_bytes(held)
        run_guest(source, Path("consumer.so"), "api")
        edit(tool, source, out, "--rename-dynamic-symbols", "matching", success=last == 0)
        if last == 0:
            data = out.read_bytes()
            assert data[copy:copy+size] == data[origin:origin+size] == held[copy:copy+size]
            run_guest(out, client, "zip")


def exercise(work, selected, previous, revised):
    runpy.run_path(str(FIXTURE))["main"](work, [], worlds=True)
    source, final = Path("split-distinct"), Path("split-final")
    assert edit(selected, source, final, "--set-rpath", "$ORIGIN/new", "--print-rpath") == OLD
    assert versions(final.read_bytes()) == versions(source.read_bytes())
    named, worlds = versions(final.read_bytes())
    assert named[2:4] == b"\x0f\0" and [int.from_bytes(w[2:4], "little") for w in worlds] == [15,15,29,29,29]
    Path("matching").write_text("api zip\n")
    Path("missing").write_text("absent x\n")
    for original, stdout in [(source, OLD), (final, NEW)]:
        for mapping in ("missing", "matching"):
            args = ("--print-rpath", "--rename-dynamic-symbols", mapping)
            target = Path(original.name + "-" + mapping)
            assert edit(previous, original, target, *args, success=False) == stdout
            assert edit(revised, original, target, *args) == stdout
            if mapping == "missing":
                assert original.read_bytes() == target.read_bytes()
            assert versions(target.read_bytes()) == (named, worlds)
    peer = Path("renamed-consumer.so")
    edit(revised, "consumer.so", peer, "--rename-dynamic-symbols", "matching")
    result = Path("split-final-matching")
    run_guest(final, Path("consumer.so"), "api")
    run_guest(Path("split-final-missing"), Path("consumer.so"), "api")
    run_guest(result, peer, "zip")
    run_guest(result, Path("consumer.so"), "zip", success=False)
    for options in [("--set-rpath", "$ORIGIN/new", "--rename-dynamic-symbols", "matching"),
                    ("--rename-dynamic-symbols", "matching", "--set-rpath", "$ORIGIN/new")]:
        assert edit(revised, source, Path("joint"), "--print-rpath", *options) == OLD
        assert Path("joint").read_bytes() == result.read_bytes()
    note_control(revised, final, peer)


def broader_reading(work, lean):
    root = HERE.parents[4]
    case = runpy.run_path(str(root / "research/denotation/package-binding/version-index.py"))
    case["prepare"](work)  # Build the private old/new providers for the recorded requester.
    with tarfile.open(case["CASE"] / "recorded-files.tar.gz") as bundle:
        src = bundle.extractfile("source.so").read()
    hashes = ["4fe9c8c8dddbb3b6b9d321d2804f3d000a69395071697d67f65d654077831360",
              "9c6ecacda8892e889e706f39d03dfb9ae15f39d87b829907ee685da9c89d3d17"]
    _, sections = directories(src)
    verneed, = (s for s in sections if s[1] == 0x6ffffffe)
    aux = verneed[4] + struct.unpack_from("<I", src, verneed[4] + 8)[0]
    assert aux == 792 and struct.unpack_from("<I", src, aux)[0] == 0x05aa7921
    files = []
    env = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    for bit, digest in enumerate(hashes):
        raw = bytearray(src)
        raw[aux] ^= bit
        file = work / f"hash-{bit}.so"
        file.write_bytes(raw)
        assert hashlib.sha256(raw).hexdigest() == digest
        for mode in [os.RTLD_LAZY, os.RTLD_NOW]:
            q = subprocess.run([sys.executable, "-c", case["GUEST"], file, str(mode), str(aux)],
                               env=env, capture_output=True)
            if bit:
                assert q.returncode and b"VERS_1" in q.stderr and b"not found" in q.stderr, q.stderr
            else:
                assert q.returncode == 0 and q.stdout == b"35 99 33\n", (q.stdout, q.stderr)
        files.append(file)
    probe = work / "Raw.lean"
    probe.write_text("""import Editor.SymbolRename
def main (args : List String) : IO Unit := do
  let [p,q] := args | throw (IO.userError "expected two ELF files")
  let a ← IO.ofExcept (Editor.SymbolRename.read (← IO.FS.readBinFile p))
  let b ← IO.ofExcept (Editor.SymbolRename.read (← IO.FS.readBinFile q))
  unless a.names.size == 5 && decide (a.notes = b.notes) && decide (a = b) do
    throw (IO.userError "broader ordinal reading distinguished the changed version hash")
""")
    env["LEAN_PATH"] = str(root / "editor/.lake/build/lib/lean")
    subprocess.run([lean, "--run", probe, *files], env=env, check=True)
    print("Equal complete broader readings. Original calls 35/99; changed Vernaux hash loses VERS_1 in both binding modes.")


if __name__ == "__main__":
    if sys.argv[1] == "--guest":
        guest(Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4], sys.argv[5] == "1")
    elif sys.argv[1] == "--broader-reading":
        with TemporaryDirectory() as work:
            broader_reading(Path(work), sys.argv[2])
    else:
        tools = [Path(s).resolve() for s in sys.argv[1:]]
        with TemporaryDirectory() as work:
            exercise(work, *tools)
