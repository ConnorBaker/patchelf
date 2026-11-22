"""Check the other program header written by this ADD with the actual ordinary VM."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
priority = here.parents[1]
g = runpy.run_path(str(priority.parents[2] / "reached/replay.py"))
shadow = runpy.run_path(str(priority.parent / "shadow.py"))["shadow"]
move = runpy.run_path(str(priority / "address-observer.py"))["move_observer"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main(lean, lib):
    env = dict(os.environ, LEAN_PATH=str(lib.resolve()))
    results = {}
    with tempfile.TemporaryDirectory(prefix="elf-other-metadata-") as scratch:
        w = Path(scratch)
        (w / "Main.lean").write_text("import Patchelf.Main\n")
        variants = {(key, entry, hidden): source for key, entry, hidden, source in g["sources"](w)}
        original, _ = shadow(variants["client.so", 0x3d0, False].read_bytes(), g["FIX"]["sections"], "nobits", header="file")
        assert sha(original) == "d02c7044b0f4dcce785c322bbae68bb648d704803225d3cb67ab9b951d99c976"
        src, dest, alt, raw = [w / name for name in ("original.so", "result.so", "alternative.so", "partial.so")]
        src.write_bytes(original)
        command = [lean, "--run", w / "Main.lean", "--add-rpath", "x", "--output", dest, src]
        subprocess.run(command, env=env, check=True)
        accepted = dest.read_bytes()
        assert sha(accepted) == "aaa68d50b991b996e13ae2ba7fc0db53fd51bb02bb1301b473f19567b3d135c0"
        for role, address in [("load_offset",128),("dynamic_offset",184),("dynamic_address",192),
                              ("dynamic_file_size",208),("dynamic_memory_size",216)]:
            src.write_bytes(move(original, address))
            proposed = move(accepted, address)
            if role.endswith("size"):
                proposed[208:224] = original[208:224]
            alt.write_bytes(proposed)
            dest.write_bytes(b"sentinel")
            state = dest.stat()
            proc = subprocess.run(command, env=env, capture_output=True, text=True)
            row = {"original":sha(src.read_bytes()), "ordinary":proc.returncode, "error":proc.stderr.strip(),
                   "intact_on_refusal":None if not proc.returncode else (dest.read_bytes() == b"sentinel" and
                        (dest.stat().st_mtime_ns,dest.stat().st_mode) == (state.st_mtime_ns,state.st_mode))}
            probe = subprocess.run([lean, "--run", here/"Observe.lean", src, alt, raw, str(address)],
                                   env=env, check=True, capture_output=True, text=True)
            row["actual_reader"] = probe.stdout.splitlines()
            for label, path in [("source",src),("prepared",raw),("alternative",alt)]:
                v = subprocess.check_output([sys.executable,"-IS",priority/"live.py",path,str(address)],text=True).strip()
                row[label] = {"sha256":sha(path.read_bytes()),"live":list(map(int,v.split()))}
            if role == "dynamic_file_size":
                row["capacities"] = {}
                for capacity in (32, 192, 208, 209, 288, 544, 4128):
                    extended = bytearray(proposed)
                    struct.pack_into("<QQ", extended, 208, capacity, capacity)
                    alt.write_bytes(extended)
                    reread = subprocess.run([lean, "--run", here/"Observe.lean", src, alt, raw, str(address)],
                                            env=env, capture_output=True, text=True, check=True)
                    record = {"sha256":sha(extended), "readback":reread.stdout.splitlines()[-2], "complete_declaration":reread.stdout.splitlines()[-1]}
                    invoke = subprocess.run([sys.executable, "-IS", priority/"live.py", alt, str(address)],
                                            capture_output=True, text=True)
                    record["process"] = [invoke.returncode, invoke.stdout.strip()]
                    if capacity in (288, 544):
                        repeated = w / "repeated.so"
                        repeated.write_bytes(b"sentinel")
                        action = subprocess.run([lean, "--run", w/"Main.lean", "--add-rpath","y",
                                                 "--output",repeated,alt],env=env,capture_output=True,text=True)
                        record["second_add"] = [action.returncode, action.stderr.strip(), sha(repeated.read_bytes())]
                        if not action.returncode:
                            path = subprocess.check_output([lean,"--run",w/"Main.lean","--print-rpath",repeated],env=env,text=True)
                            guest = subprocess.run([sys.executable,"-IS",priority/"live.py",repeated,str(address)],
                                                   capture_output=True,text=True)
                            record["second_path_and_process"] = [path.strip(), guest.returncode, guest.stdout.strip()]
                    row["capacities"][str(capacity)] = record
            results[role] = row
    expected = json.loads((here / "extended.json").read_text())
    assert results == expected, results
    print("Five original-file controls and seven declared capacities matched.")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
