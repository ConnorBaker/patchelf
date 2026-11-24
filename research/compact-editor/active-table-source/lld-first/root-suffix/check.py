"""Rebuild the root law and observe the same suffix in the LLD package and a compiled reader."""
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import tarfile
import tempfile

here = Path(__file__).resolve().parent
h = runpy.run_path(str(here.parent / "readers/replay.py"))
run, sha, repo, sdk = (h[k] for k in ("run", "sha", "REPO", "SDK"))
editor, request = h["LEAN"], h["REQUEST"]


def build(w):
    release = h["SOURCE"]
    with tarfile.open(fileobj=io.BytesIO(run("git", "-C", repo, "archive", release, "editor").stdout)) as archive:
        archive.extractall(w, filter="data")
    proofs = w / "editor/proofs"
    batteries = proofs / ".lake/packages/batteries"
    batteries.parent.mkdir(parents=True)
    run("git", "clone", "-q", "--shared", repo/"editor/proofs/.lake/packages/batteries", batteries)
    pin = json.loads((proofs/"lake-manifest.json").read_text())["packages"][0]["rev"]
    run("git", "-C", batteries, "checkout", "-q", "--detach", pin)
    env = os.environ | {"PATH": str(sdk)+":"+os.environ["PATH"]}
    run("lake", "build", "+Editor.DynamicPrefixProof", "+Batteries.Tactic.OpenPrivate", cwd=proofs, env=env)
    env["LEAN_PATH"] = str(w)+":"+run("lake", "env", "printenv", "LEAN_PATH", cwd=proofs, env=env).stdout.decode().strip()
    for mod in ("RootSuffix", "Observe"):
        shutil.copyfile(here/(mod+".lean"), w/(mod+".lean"))
        run("lean", "-DwarningAsError=true", "-o", mod+".olean", mod+".lean", cwd=w, env=env)
    (w/"Audit.lean").write_text("import Observe\n#print axioms RootSuffix.joint_iff\n")
    result = run("lean", "-DwarningAsError=true", "-o", "Audit.olean", "Audit.lean", cwd=w, env=env)
    run("leanchecker", "--fresh", "Audit", cwd=w, env=env)
    return env, result.stdout.decode().strip()


def scan(w, env, path, later_va, active_name, later_name):
    data = path.read_bytes()
    _, _, ps, ss = h["directory"](data)
    d, = [p for _,p in ps if p[0] == 2]
    section, = [s for _,s in ss if s[1] == 6]
    strings = ss[section[6]][1]
    def mapped(va, n):
        owner, = [p for _,p in ps if p[0] == 1 and p[3] <= va and va+n <= p[3]+p[5]]
        off = owner[2]+va-owner[3]
        return off, data[off:off+n]
    table_off, table = mapped(d[3], d[5])
    assert (table_off, len(table)) == (d[2], d[5]) == (section[4], section[5])
    assert section[3] == d[3] and later_va >= d[3] and (later_va-d[3]) % 16 == 0
    raw = list(h["DYN"].iter_unpack(table))
    skip = (later_va-d[3])//16
    roots = []
    for rows, spelling in ((raw, active_name), (raw[skip:], later_name)):
        null = next(i for i,(tag,_) in enumerate(rows) if tag == 0)
        live = rows[:null]
        tags = dict(live)
        offset, pool = mapped(tags[5], tags[10])
        assert (offset, len(pool)) == (strings[4], strings[5])
        path_rows = [(i,v) for i,(tag,v) in enumerate(live) if tag == 29]
        name = pool[path_rows[-1][1]:].split(b"\0",1)[0] if path_rows else b""
        assert name == spelling.encode()
        roots.append({"stop_at_row":null, "string_table_va":tags[5], "runpath_rows":path_rows, "read":spelling})
    run("lean", "-DwarningAsError=true", "--run", w/"Observe.lean", path, str(skip), active_name, later_name, env=env)
    return {"active_root":d[3], "second_root":later_va, "readers":roots, "sha256":sha(data)}


def read_guest(exe, expected):
    process = run(exe, expected, check=False)
    value, = re.findall(rb"^\s*\d+: ([0-9a-f]+)\s+\d+ \w+\s+LOCAL\s+\w+\s+\d+ _DYNAMIC$",
                        run("readelf", "-sW", exe).stdout, re.M)
    return {"status":process.returncode, "stdout":process.stdout.decode().strip(), "symbol":hex(int(value,16))}


def guest(w, linker, old):
    exe = w/"reader"
    extra = ["-Wl,-rpath,"+old] if old else []
    run("cc", "-O0", "-no-pie", "-fno-pie", "-fuse-ld="+linker, "-rdynamic", "-Wl,--version-script=vexe.map",
        *extra, "-o", exe.name, here.parent/"linked-reader.c", cwd=w)
    state = read_guest(exe, old)
    assert state["status"] == 0 and f"linked={old} active={old} value=42" in state["stdout"]
    return exe, state


def verify(w):
    assert sha(editor.read_bytes()) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    env, axioms = build(w)
    h["sources"](w)
    pool_cmd = ["lean","-DwarningAsError=true","--run",here.parent/"readers/Pool.lean"]
    package = h["qualify"](w, "vexe-lld", 0, pool_cmd, env)
    def original_root(file):
        return next(p[3] for _,p in h["directory"](file.read_bytes())[2] if p[0] == 2)
    official = scan(w, env, w/"vexe-lld0/result", original_root(w/"vexe-lld"), request, "")
    assert official["sha256"] == package["output_sha256"]
    original, before = guest(w, "lld", "")
    data = original.read_bytes()
    src = h["image"](data)
    index, = struct.unpack("<Q",src[-1](src[0][25],8))
    old = h["prepare"](data, index, w, pool_cmd, env)
    out = w/"result"
    run(editor,"--set-rpath",request,"--output",out,old)
    out.chmod(0o755)
    after = read_guest(out,request)
    assert after["status"] == 1 and f"linked= active={request} value=42" in after["stdout"]
    addresses = [int(x,16) for x in re.findall(r"\w+_table=(0x\w+)", after["stdout"])]
    assert addresses == [original_root(original), original_root(out)] and addresses[0] == addresses[1]+16
    assert int(after["symbol"],16) == addresses[1]
    negative = scan(w, env, out, addresses[0], request, "")
    assert sha(data) == json.loads((here.parent/"linked-reader.json").read_text())["cases"]["first"]["sha256"]
    positive, baseline = guest(w,"bfd","/short")
    run(editor, "--set-rpath", request, "--output", out, positive)
    out.chmod(0o755)
    same = read_guest(out, request)
    assert same["status"] == 0 and f"linked={request} active={request} value=42" in same["stdout"]
    positive_suffix = scan(w, env, out, original_root(out)+16, request, request)
    return {"editor":sha(editor.read_bytes()), "proof_source":h["SOURCE"], "axioms":axioms,
            "upstream_lld":{"source":package["source_sha256"], "result":official, "package_value":package["final_readings"]["value"]},
            "compiled_lld":{"source":sha(data), "original":before, "result":negative, "process":after},
            "gnu_existing":{"original":baseline, "process":same, "file_second_row_control":positive_suffix}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-root-suffix-") as tmp:
        print(json.dumps(verify(Path(tmp)), indent=2, sort_keys=True))
