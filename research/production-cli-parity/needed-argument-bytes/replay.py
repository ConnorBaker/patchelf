"""Run the real argv/ELF/loader comparison on a little-endian ELF64 glibc host."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
for arg in ("candidate", "parent", "upstream", "true", "repo", "out"):
    p.add_argument("--" + arg, type=Path, required=True)
args = p.parse_args()
bins = {key: getattr(args, key).resolve() for key in ("candidate", "parent", "upstream")}
sha = lambda data: hashlib.sha256(data).hexdigest()
test = subprocess.check_output(["git", "-C", args.repo, "show",
    "1fc1742:lean/tests/test-flag-maps.sh"], text=True)
# Use exactly the two-provider fixture and PT/SHT ELF inspector exercised by the shipped test.
fixture = test[test.index("for name in alpha beta;"):test.index('"$bin" --replace-needed libalpha.so')]
block = test.split('python3 - "$bin" <<\'PY\'\n')[1].split("\nPY\n")[0]
defs = [n for n in ast.parse(block).body if isinstance(n, ast.FunctionDef) and n.name in ("sections", "observe")]
ns = {"os": os, "struct": struct}
exec(compile(ast.Module(defs, []), "shipped-elf-inspector", "exec"), ns)
records = {}
env = {k: os.environ[k] for k in ("PATH", "CC", "LANG", "LC_ALL") if k in os.environ}

def edit(exe, src, dst, pairs):
    argv = [arg for pair in pairs for arg in ("--replace-needed", *pair)]
    return subprocess.run([exe, "--output", dst, *argv, src], cwd=dst.parent,
                          env=env, capture_output=True, timeout=15)

def names(blob):
    return [[os.fsencode(name).hex() for name in row] for row in ns["observe"](blob)]

def first_aux_hash(blob):
    _, _, vr = ns["sections"](blob)[".gnu.version_r"]
    base = vr[4]
    offset, = struct.unpack_from("<I",blob,base+8)
    return struct.unpack_from("<I",blob,base+offset)[0]

def wanted(obs, pairs):
    m = {x.hex(): y.hex() for x,y in pairs}
    return [[m.get(name, name) for name in row] for row in obs]

def replace_cstring(blob, old, new):
    assert len(new) <= len(old) and blob.count(old + b'\0') == 1
    return blob.replace(old + b'\0', new.ljust(len(old) + 1, b'\0'))

with TemporaryDirectory(prefix="raw needed ") as td:
    d = Path(td)
    subprocess.run(["sh", "-ec", fixture], cwd=d, env=env, check=True)
    source = (d/"both.so").read_bytes()
    bad, other, literal = b"@\xff", b"@\xfe", "@�".encode()
    for label, initial, pairs in [
        ("genuine-vs-invalid", (bad, literal), [(bad,b"@allocated-\xff")]),
        ("absent-invalid-key", (literal, b"second"), [(bad,b"@allocated-\xff")]),
        ("raw-duplicate-cycle", (bad,other), [(bad,b"ignored"),(other,bad),(bad,other)]),
        ("raw-suffix", (bad,other), [(bad,b"\xff"),(other,b"\xfe")]),
        ("overlapping-version-hash", (bad,other), [(bad,b"\xff"),(other,b"\xfe")]),
    ]:
        blob = source
        for old, new in zip((b"libalpha.so", b"libbeta.so"), initial):
            blob = replace_cstring(blob, old, new)
        overlap = label == "overlapping-version-hash"
        if overlap:
            blob = bytearray(blob)
            _, _, vr = ns["sections"](blob)[".gnu.version_r"]
            struct.pack_into("<I", blob, vr[4]+8, 4)
            struct.pack_into("<I", blob, vr[4]+16, 0)
            blob = bytes(blob)
        before = names(blob)
        src = d/(label+".so")
        src.write_bytes(blob)
        world = d/(label+"-providers")
        world.mkdir()
        for raw, provider in zip(initial, ("libalpha.so", "libbeta.so")):
            (world/os.fsdecode(dict(pairs).get(raw, raw))).symlink_to(d/provider)
        entry = dict(source_sha256=sha(blob), source=before, expected=wanted(before,pairs),
                     arguments=[[x.hex(), y.hex()] for x,y in pairs], runs={})
        records[label] = entry
        if overlap:
            entry["source_first_aux_hash"] = first_aux_hash(blob)
        for impl, exe in bins.items():
            dst = d/(label+"-"+impl+".so")
            sentinel = b"original destination"
            dst.write_bytes(sentinel)
            job = edit(exe,src,dst,pairs)
            out = dst.read_bytes()
            run = dict(exit=job.returncode, source_unchanged=src.read_bytes()==blob,
                       output_sha256=sha(out), sentinel=out==sentinel, stderr=job.stderr.hex())
            entry["runs"][impl] = run
            assert run["source_unchanged"]
            if job.returncode == 0:
                if overlap:
                    run["first_aux_hash"] = first_aux_hash(out)
                try:
                    run["names"] = names(out)
                except AssertionError:
                    run["names"] = None
                if not overlap:
                    native = subprocess.run([sys.executable,"-c",
                        "import ctypes,sys; assert ctypes.CDLL(sys.argv[1]).sum()==2",dst],
                        env=env|{"LD_LIBRARY_PATH":str(world),"LD_BIND_NOW":"1"},capture_output=True)
                    run["native_exit"] = native.returncode
            if impl == "candidate" and overlap:
                assert job.returncode != 0 and out == sentinel, run
            if impl != "parent" and not overlap:
                assert run["names"] == entry["expected"] and run["native_exit"] == 0, run
        if label in ("genuine-vs-invalid", "absent-invalid-key", "raw-duplicate-cycle"):
            assert entry["runs"]["parent"]["names"] != entry["expected"]
    # On the installed executable the only changed source bytes are in one dependency name.
    old = b"libc.so.6"
    blob = replace_cstring(args.true.read_bytes(),old,b"\xffibc.so.6")
    src = d/"true-raw"
    src.write_bytes(blob)
    records["true"] = {"source_sha256":sha(blob),"runs":{}}
    for impl,exe in bins.items():
        dst = d/("true-"+impl)
        q = edit(exe,src,dst,[(b"\xffibc.so.6",old)])
        assert q.returncode == 0 and src.read_bytes() == blob
        dst.chmod(0o755)
        run = subprocess.run([dst],capture_output=True,env=env)
        printed = subprocess.check_output([exe, "--print-needed",dst],env=env)
        records["true"]["runs"][impl] = dict(needed=printed.hex(),native_exit=run.returncode,
                                              output_sha256=sha(dst.read_bytes()))
        assert (run.returncode == 0) == (impl != "parent")
args.out.write_text(json.dumps({"binaries":{k:sha(f.read_bytes()) for k,f in bins.items()},
                                "cases":records},indent=2)+"\n")
