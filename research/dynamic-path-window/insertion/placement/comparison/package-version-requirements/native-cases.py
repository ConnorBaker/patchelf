"""Run the saved public-cases.py apt inputs and outputs under this host's loader."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import struct
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def interpreter(data):
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", data, phoff + i * stride) for i in range(count)]
    segment, = [p for p in segments if p[0] == 3]
    path = data[segment[2]:segment[2] + segment[5]]
    assert path.endswith(b"\0") and b"\0" not in path[:-1]
    return Path(path[:-1].decode())


def main(directory):
    public = json.loads(Path(__file__).with_name("public-controls.json").read_text())
    loader = interpreter((directory / "apt input").read_bytes())
    result = {"machine": platform.machine(), "interpreter": str(loader),
              "interpreter_sha256": digest(loader.read_bytes()), "files": {}}
    with tempfile.TemporaryDirectory() as scratch:
        exe = Path(scratch) / "apt"
        exe.touch(mode=0o700)
        for family, expected in public.items():
            if family == "installed_definitions":
                continue
            accepted = {row[0]: row[3] for row in expected["branches"] if len(row) == 5}
            for suffix, sha in [("input", expected["input"]), ("stored result", accepted.get("libc.so.6")),
                                ("fresh result", accepted.get("$ORIGIN/lib"))]:
                name = family + " " + suffix
                data = (directory / name).read_bytes()
                if sha is None:
                    assert data == b"destination sentinel"
                    continue
                assert digest(data) == sha and interpreter(data) == loader
                exe.write_bytes(data)
                modes = {}
                for mode in ("default", "eager"):
                    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
                    if mode == "eager":
                        env["LD_BIND_NOW"] = "1"
                    run = subprocess.run([exe, "--version"], cwd=scratch, env=env, capture_output=True)
                    assert (run.returncode, run.stdout, run.stderr) == (0, b"apt 2.8.4 (arm64)\n", b""), name
                    modes[mode] = run.returncode
                result["files"][name] = {"sha256": sha, "exit": modes}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="fixture directory created by public-cases.py")
    print(json.dumps(main(parser.parse_args().directory), indent=2))
