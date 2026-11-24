"""Compare the executable's link-time DYNAMIC reader with the active table on first and growing SET."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REV = "2b4b49d36b62690860414dd127f567be4f1f3208"
ENV = {"PATH": "/usr/bin:/bin:/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin", "LC_ALL": "C"}
SELECTED = runpy.run_path(str(HERE.parent / "lld-startup/historical.py"))["BASELINE"]
TARGET = "/lib/" + "r" * 200


def run(*args, cwd=None, check=True):
    return subprocess.run(args, cwd=cwd, env=ENV, capture_output=True, check=check)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def read(exe, expected):
    result = run(exe, expected, check=False)
    sym = run("readelf", "-sW", exe).stdout
    value, = re.findall(rb"\d+: ([0-9a-f]+)\s+\d+ NOTYPE\s+LOCAL\s+HIDDEN\s+\d+ _DYNAMIC$", sym, re.M)
    return {"status": result.returncode, "stdout": result.stdout.decode().strip(), "symbol": hex(int(value, 16))}


def compare(tmp, candidates):
    (tmp / "vexe.map").write_text("MYAPP_1.0 { global: exported_api; local: *; };\n")
    for name in ("patchelf.cc", "elf.h", "patchelf.h"):
        (tmp / name).write_bytes(run("git", "-C", ROOT, "show", f"{REV}:src/{name}").stdout)
    run("c++", "-std=c++17", "-O1", "patchelf.cc", "-o", "upstream", cwd=tmp)
    editors = {"selected": SELECTED, "upstream": tmp / "upstream"} | candidates
    assert sha(SELECTED) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    cases = {}
    for key, old in (("first", ""), ("existing", "/short")):
        exe, out = tmp / "reader", tmp / "edited"
        extra = ["-Wl,-rpath," + old] if old else []
        run("cc", "-O0", "-no-pie", "-fno-pie", "-fuse-ld=lld", "-rdynamic", "-Wl,--version-script=vexe.map",
            *extra, "-o", exe.name, HERE / "linked-reader.c", cwd=tmp)
        original = read(exe, old)
        assert original["status"] == 0 and f"linked={old} active={old} value=42" in original["stdout"]
        cases[key] = {"original": original, "sha256": sha(exe), "editors": {}}
        for name, editor in editors.items():
            pair = []
            for printed in (False, True):
                out.write_bytes(b"sentinel")
                result = run(editor, *(["--print-rpath"] if printed else []), "--set-rpath", TARGET,
                             "--output", out, exe, check=False)
                assert result.stdout == ((old+"\n").encode() if printed else b"")
                state = {"status": result.returncode, "stderr": result.stderr.decode().strip()}
                if result.returncode:
                    assert out.read_bytes() == b"sentinel"
                else:
                    out.chmod(0o755)
                    assert run(editor, "--print-rpath", out).stdout == (TARGET+"\n").encode()
                    state.update(sha256=sha(out), guest=read(out, TARGET))
                pair.append(state)
            assert pair[0] == pair[1]
            cases[key]["editors"][name] = pair[0]
    return {"upstream": REV, "native": {k: sha(v) for k, v in editors.items()}, "cases": cases}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-linked-reader-") as directory:
        print(json.dumps(compare(Path(directory), {"candidate": args.candidate.resolve()} if args.candidate else {}),
                         indent=2, sort_keys=True))
