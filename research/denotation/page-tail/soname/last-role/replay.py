"""Run duplicate/absent SONAMEs through two ordinary editors and a fresh glibc link map."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inspect(file):
    data = file.read_bytes()
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    ph = [struct.unpack_from("<II6Q", data, phoff+i*stride) for i in range(count)]
    dyn, = [p for p in ph if p[0] == 2]
    rows = []
    for pos in range(dyn[2], dyn[2]+dyn[5], 16):
        tag, value = struct.unpack_from("<QQ", data, pos)
        if tag == 0:
            break
        rows.append((tag, value, pos))
    addr, = [v for t, v, p in rows if t == 5]
    size, = [v for t, v, p in rows if t == 10]
    off, = [p[2]+addr-p[3] for p in ph if p[0] == 1 and p[3] <= addr and addr+size <= p[3]+p[5]]
    pool = data[off:off+size]
    return rows, [[t, v, pool[v:pool.index(0, v)].decode()] for t, v, p in rows if t in (1, 14, 15, 29)], pool


def loaded(file):
    try:
        obj = ctypes.CDLL(file, mode=os.RTLD_NOW)
    except OSError as e:
        return {"failure": str(e).split(": ")[-1]}
    result = {"call": obj.call()}
    for name in ("firstalias", "lastalias", "freshalias", "libzzroledep.so"):
        try:
            alias = ctypes.CDLL(name, mode=os.RTLD_NOLOAD | os.RTLD_NOW)
            result[name] = "same" if alias._handle == obj._handle else "different"
        except OSError:
            result[name] = "missing"
    return result


def replay(work, editors):
    def run(*args):
        return subprocess.check_output(args, cwd=work)
    def probe(file):
        return json.loads(subprocess.check_output([sys.executable, "-IS", Path(__file__).resolve(), "--probe", file],
            env={**os.environ, "LD_LIBRARY_PATH": str(work/"deps")}))
    (work/"deps").mkdir()
    (work/"dep.c").write_text("int token(void){return 42;}\n")
    (work/"main.c").write_text("extern int token(void); int call(void){return token();} int lastalias;\n")
    run("cc", "-fPIC", "-c", "dep.c", "main.c")
    run("ld", "-shared", "--build-id=none", "-soname", "libzzroledep.so", "-o", "deps/libzzroledep.so", "dep.o")
    run("ld", "-shared", "--build-id=none", "--disable-new-dtags", "--hash-style=both", "-z", "now",
        "-soname", "firstalias", "-rpath", "firstalias", "-o", "named", "main.o", "-Ldeps", "-lzzroledep")
    base = work/"named"
    rows, _, pool = inspect(base)
    stop = rows[-1][2]+16
    first, = [p for t, v, p in rows if t == 14]
    data = bytearray(base.read_bytes())
    assert data[stop:stop+32] == bytes(32)
    struct.pack_into("<QQ", data, stop, 14, pool.index(b"lastalias\0"))
    (work/"duplicate").write_bytes(data)
    second = data.copy()
    struct.pack_into("<Q", second, first+8, pool.index(b"libzzroledep.so\0"))
    (work/"needed-alias").write_bytes(second)
    broken = data.copy()
    struct.pack_into("<Q", broken, first+8, 32767)
    (work/"bad-first").write_bytes(broken)
    struct.pack_into("<QQ", data, stop, 0, 0)
    struct.pack_into("<Q", data, first, 24)  # DT_BIND_NOW
    (work/"absent").write_bytes(data)
    result = {}
    for name, editor in editors.items():
        cases = result[name] = {"editor": digest(editor), "origins": {}}
        for shape, names in {"duplicate": ["lastalias", "firstalias", "freshalias", "libzzroledep.so", ""],
                "needed-alias": ["freshalias"], "absent": ["freshalias", ""]}.items():
            src = work/shape
            prior = inspect(src)[1]
            original = probe(src)
            record = cases["origins"][shape] = {"source": digest(src), "rows": prior, "original": original, "requests": {}}
            assert original["call"] == 42
            for request in names:
                out = work/"output"
                run(editor, "--set-soname", request, "--output", out, src)
                run_editor = editors.get("lean")
                if run_editor:
                    run(run_editor, "validate", out)
                actual = inspect(out)[1]
                expected = [[t, s] for t, v, s in prior]
                which = [i for i, (t, _) in enumerate(expected) if t == 14]
                if which:
                    expected[which[-1]] = [14, request]
                else:
                    expected.insert(0, [14, request])
                assert [[t, s] for t, _, s in actual] == expected
                assert run(editor, "--print-soname", out) == ((request+"\n").encode() if request else b"")
                effect = probe(out)
                if request == "libzzroledep.so":
                    assert effect == {"failure": "token"}
                else:
                    assert effect["call"] == 42
                    if request:
                        assert effect[request] == "same"
                if request == "lastalias":
                    assert src.read_bytes() == out.read_bytes()
                record["requests"][request] = {"output": digest(out), "rows": actual, "resolve": effect}
                out.unlink()
        bad = work/"bad-first"
        bad_guest = probe(bad)
        assert bad_guest["call"] == 42 and bad_guest["lastalias"] == "same"
        errors = []
        for args in [["--print-soname", bad], ["--set-soname", "lastalias", "--output", work/"rejected", bad]]:
            r = subprocess.run([editor, *args], capture_output=True)
            assert r.returncode and b"index out of bounds" in r.stderr and not (work/"rejected").exists()
            errors.append(r.stderr.decode().strip())
        cases["unreadableEarlierName"] = {"source": digest(bad), "loader": bad_guest, "errors": errors}
    return result


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--probe":
        print(json.dumps(loaded(sys.argv[2])))
    else:
        p = argparse.ArgumentParser()
        for key in ("lean", "upstream", "out"):
            p.add_argument("--"+key, type=Path, required=True)
        args = p.parse_args()
        with tempfile.TemporaryDirectory() as t:
            result = replay(Path(t), {"lean": args.lean.resolve(), "cpp": args.upstream.resolve()})
        args.out.write_text(json.dumps(result, indent=2)+"\n")
