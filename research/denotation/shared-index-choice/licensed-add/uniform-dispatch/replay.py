"""Verify the 6031 parent, rebuild only its affected interfaces, run the real command and load the outputs."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PRIOR = runpy.run_path(str(HERE.parent.parent / "reached/replay.py"))
sha = PRIOR["sha"]


def rebound(source, public, sdk, directory):
    parent = json.loads(gzip.decompress((HERE.parent / "bindings.json.gz").read_bytes()))
    selected = json.loads(gzip.decompress((HERE / "reverse.json.gz").read_bytes()))
    assert parent["product"] == selected["parent"]
    graph = parent["graph"]
    reverse = selected["reverse"]
    tier = directory / "lib"
    tier.mkdir()
    version = subprocess.check_output(["git", "-C", ROOT, "show", selected["parent"] + ":version"])
    (directory / "version").write_bytes(version)
    for module, row in graph.items():
        prefix = source if module.startswith(("Patchelf.", "Cli.")) else public
        rel = Path(*module.split("."))
        orig, dst = prefix / rel, tier / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        for ext, digest in {".lean": row["source"], **row["facets"]}.items():
            data = orig.with_suffix(ext).read_bytes()
            assert sha(data) == digest, (module, ext)
            if ext == ".lean" or module not in reverse:
                dst.with_suffix(ext).write_bytes(data)
    for patch, strip in [("product.patch", "-p2"), ("public.patch", "-p1")]:
        subprocess.run(["patch", "-s", strip, "-i", HERE / patch], cwd=tier, check=True)
    env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"], "LEAN_PATH": str(tier)}
    def compile_module(name):
        rel = Path(*name.split("."))
        subprocess.run([sdk / "lean", "-j1", "-DwarningAsError=true", "-o",
                        rel.with_suffix(".olean"), rel.with_suffix(".lean")], cwd=tier, env=env, check=True)
        dest = tier / rel
        row = reverse[name]
        for ext, h in {".lean": row["source"], **row["facets"]}.items():
            assert sha(dest.with_suffix(ext).read_bytes()) == h, (name, ext)
    pending = set(reverse)
    with concurrent.futures.ThreadPoolExecutor(3) as workers:
        while pending:
            level = sorted(k for k in pending if not pending.intersection(graph[k]["direct"]))
            assert level
            list(workers.map(compile_module, level))
            pending.difference_update(level)
    subprocess.run([sdk / "leanchecker", "--fresh", "FileResult"], cwd=tier, env=env, check=True)
    return tier


def adjust(src, dst, delta, size):
    data = bytearray(src.read_bytes())
    sections = PRIOR["FIX"]["sections"](data)
    for name in [".dynsym", ".symtab"]:
        table = sections[name][2]
        strings = next(h[4] for i, _, h in sections.values() if i == table[6])
        for at in range(table[4], table[4] + table[5], table[9]):
            pos = strings + struct.unpack_from("<I", data, at)[0]
            if data[pos:data.index(0, pos)] == b"watch":
                old, = struct.unpack_from("<Q", data, at+8)
                struct.pack_into("<QQ", data, at+8, old+delta, size)
                break
        else:
            raise AssertionError(name)
    dst.write_bytes(data)
    return dst


def guest(file):
    command = 'import ctypes as c,sys; h=c.CDLL(sys.argv[1]); print(h.value(),c.c_uint8.in_dll(h,"watch").value,c.c_uint16.in_dll(h,"watch").value)'
    return subprocess.check_output([sys.executable, "-c", command, file], env={"PATH": os.defpath}, text=True).strip()


def run_case(source, expected, sdk, root, wrapped, component, watch):
    before = source.read_bytes()
    assert [sha(before), guest(source)] == expected[:2]
    output = source.parent / "edited.so"
    output.write_bytes(b"sentinel")
    stamp = output.stat()
    args = [sdk / "lean", "--run", wrapped, *(["0"] if watch else []), "--add-rpath",
            component, "--output", output, source]
    p = subprocess.run(args, env={"LEAN_PATH": str(root), "PATH": os.defpath, "LC_ALL":"C"},
                       capture_output=True, text=True)
    assert not p.stdout and source.read_bytes() == before
    if p.returncode:
        assert output.read_bytes() == b"sentinel"
        assert (output.stat().st_mtime_ns,output.stat().st_mode) == (stamp.st_mtime_ns,stamp.st_mode)
        return [p.returncode, p.stderr.strip()]
    data = output.read_bytes()
    difference = [i for i,(a,b) in enumerate(zip(before,data)) if a != b]
    return [0, sha(data), len(data), guest(output), struct.unpack_from("<Q",data,65256)[0], difference[:12]]


def historic(tier, sdk, w):
    tracked = next((ROOT/"research").rglob("record-backed-roles/replay.py"))
    prior = runpy.run_path(str(tracked))
    inputs = w/"historical"
    prior["fresh"]["fixtures"](inputs)
    raw = (inputs/"common").read_bytes()
    split = runpy.run_path(str(prior["d"]/"split_rows.py"))["build"]
    for cut in (32, 96, 200):
        data = split(raw,cut)
        struct.pack_into("<I",data,64+4*56+4,6)
        (inputs/str(cut)).write_bytes(data)
    records = json.loads((HERE/"historical.json").read_text())
    for label, expected in records.items():
        src = inputs/label
        original = src.read_bytes()
        env = os.environ | {"LEAN_PATH":str(tier)}
        response = subprocess.check_output([sdk/"lean","--run",prior["old"]["FILE"]/"FileCase.lean",src],env=env,text=True)
        offered = Path(str(src)+".offered")
        dest = inputs/"cli-out"
        dest.write_bytes(b"sentinel")
        cli = subprocess.run([sdk/"lean","--run",w/"Main.lean","--add-rpath","x","--output",dest,src],
                             env=env,text=True,capture_output=True)
        assert src.read_bytes()==original
        actual=[response.strip().replace(str(src),label),sha(offered.read_bytes()) if offered.exists() else None,
                cli.returncode,cli.stderr.strip(),sha(dest.read_bytes())]
        assert actual==expected,(label,actual,expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("product", type=Path, help="authenticated 6031 flat product")
    parser.add_argument("public", type=Path, help="corresponding 6031 FileResult proof tier")
    parser.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
    parser.add_argument("--loader",type=Path,help="also rebind both uniform file proofs, test terminal aliases and the Nix loader pair")
    a = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="uniform-role-") as name:
        w = Path(name)
        trial = rebound(a.product.resolve(), a.public.resolve(), a.sdk.resolve(), w)
        inputs = {f"{kind}-{bool(entry)}-{hidden}": src for kind, entry, hidden, src in PRIOR["sources"](w)}
        records = json.loads((HERE/"results.json").read_text())
        extras = json.loads((HERE/"fallback.json").read_text())
        large = {label+"-wide":adjust(src,w/(label+"-wide"),0,2)
                 for label,src in inputs.items() if label.startswith("client.so")}
        inputs.update(large)
        high = adjust(inputs["client.so-False-False"],w/"uniform-high",1,1)
        tasks = [(inputs[k],v,"x",False) for k,v in records.items()] + [
            (high,extras["missing-high"],"missing",False),
            (inputs["client.so-False-False"],extras["registered"],"x",True),
            (inputs["client.so-False-True"],extras["missing-low"],"missing",False)]
        normal = w/"Main.lean"
        normal.write_text("import Patchelf.Main\n")
        for src, record, component, watched in tasks:
            for tier, expected in zip([a.product.resolve(),trial], record[2:]):
                actual = run_case(src,record,a.sdk.resolve(),tier,HERE/"Watch.lean" if watched else normal,component,watched)
                assert actual == expected,(src,actual,expected)
        historic(trial,a.sdk.resolve(),w)
        if a.loader is not None:
            import prefix
            old=prefix.build(w/"nix-parent",a.product.resolve(),a.public.resolve(),a.sdk.resolve(),False)
            new=prefix.build(w/"nix-trial",trial,trial,a.sdk.resolve(),True)
            nw=w/"prefix-cases"
            nw.mkdir()
            (nw/"Main.lean").write_text("import Patchelf.Main\n")
            prefix.exercise(nw,old,new,a.sdk.resolve(),a.loader.resolve())
        print("Matched the public kernel and 30 original/output/loaded-process command records.")


if __name__ == "__main__":
    main()
