"""Compare the original named path with the linked path across a cache and an empty ADD."""
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

repo, cpp, old, new = [Path(s).resolve() for s in sys.argv[1:]]
sys.path.insert(0, str(repo / "editor/tests"))
from comparison import sections

def run(*args, check=True, env=None):
    return subprocess.run(args, text=True, capture_output=True, check=check, env=env)

def split(source, old_text, named_text):
    raw = bytearray(source)
    shoff, step, rows = sections(raw)
    dyn = next(s for s in rows if s[1] == 6)
    strings = rows[dyn[6]]
    names_index = struct.unpack_from("<H", raw, 62)[0]
    old_names = rows[names_index]
    names = raw[old_names[4]:old_names[4] + old_names[5]]
    pool = raw[strings[4]:strings[4] + strings[5]]
    pos = next(i for i in range(dyn[4], dyn[4] + dyn[5], 16) if struct.unpack_from("<Q", raw, i)[0] == 29)
    index = struct.unpack_from("<Q", raw, pos + 8)[0]
    if not old_text:
        index = len(pool) - 1
        struct.pack_into("<Q", raw, pos + 8, index)
    assert pool[index:].split(b"\0",1)[0] == old_text
    prior_named = pool[:index] + named_text + b"\0" + pool[index + len(old_text) + 1:]
    # Leave the linked pool in its original load. The independent named pool has section storage.
    table = bytearray(raw[shoff:shoff + step * len(rows)])
    struct.pack_into("<I", table, dyn[6] * step, len(names))
    names += b"linked-strings\0"
    struct.pack_into("<QQ", table, names_index * step + 24, len(raw), len(names))
    raw += names
    row = list(strings)
    row[2:6] = [0, 0, len(raw), len(prior_named)]
    raw += prior_named
    raw += bytes(-len(raw) % 8)
    struct.pack_into("<Q", raw, 40, len(raw))
    struct.pack_into("<H", raw, 60, len(rows) + 1)
    return raw + table + struct.pack("<II4QII2Q", *row)

with tempfile.TemporaryDirectory(prefix="patchelf-path-source-") as temp:
    d = Path(temp)
    c = d / "lib.c"
    source, original, result = [d / f for f in ["source", "original", "result"]]
    current, alternate = d / "resident", d / "contrast"
    current.mkdir()
    alternate.mkdir()
    dep = "libjoinphase.so"
    for directory, value in [(current, 17), (alternate, 83)]:
        c.write_text(f"int provider(void) {{ return {value}; }}")
        run("cc","-shared","-fPIC",c,"-Wl,-soname,"+dep,"-o",directory/dep)
    c.write_text("extern int provider(void); int value(void) {return provider();}")
    run("cc","-shared","-fuse-ld=bfd","-fPIC",c,"-L"+str(current),"-l:"+dep,"-Wl,-rpath,"+str(current),"-o",source)
    cached = d / "cached"
    run(cpp,"--build-resolution-cache","--output",cached,source)
    assert ".note.nixos.ldcache" in run("readelf","-SW",cached).stdout
    env = dict(os.environ, LD_LIBRARY_PATH=str(current))
    for has_note, base in [(False,source), (True,cached)]:
        for nonempty in [False,True]:  # empty versus nonempty original runtime value; role exists in both
            runtime = os.fsencode(current) if nonempty else b""
            for agrees in [False, True]:
                named = runtime if agrees else os.fsencode(alternate)
                original.write_bytes(split(base.read_bytes(),runtime,named))
                assert run(cpp,"--print-rpath",original).stdout == os.fsdecode(named)+"\n"
                load = 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())'
                assert run(sys.executable,"-c",load,original,env=env).stdout == "17\n"
                for force in [False,True]:
                    args = ["--force-rpath"] if force else []
                    for component in ["", str(alternate)]:
                        for label, tool in [("cpp",cpp),("c700",old),("checked",new)]:
                            result.write_bytes(b"sentinel")
                            r = run(tool, "--no-clobber-old-sections", "--print-rpath", *args, "--add-rpath", component,
                                    "--output", result, original, check=False)
                            assert r.stdout == os.fsdecode(named)+"\n"
                            if r.returncode:
                                assert result.read_bytes() == b"sentinel"
                                if label == "checked" and not agrees:
                                    assert "named and linked original search paths differ" in r.stderr
                                observation = r.stderr.strip()
                            else:
                                shown = run(tool,"--print-rpath",result).stdout.rstrip("\n")
                                if label == "checked": assert agrees
                                if label != "c700": assert shown == (os.fsdecode(named)+":" if named else "")+component
                                cache = ".note.nixos.ldcache" in run("readelf","-SW",result).stdout
                                call = run(sys.executable,"-c",load,result,check=False,env=env)
                                observation = f"named={shown!r} note={cache} load={call.stdout.strip()!r}"
                            print(label, "cached", has_note, "linked-empty", not nonempty, "agrees", agrees,
                                  "force", force, "operand-empty", not component, r.returncode, observation, flush=True)
