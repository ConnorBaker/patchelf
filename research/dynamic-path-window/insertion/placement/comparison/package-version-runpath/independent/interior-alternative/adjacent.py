"""Check whether an interior pool position preserves the actually observed version name."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile


def run(source, lake, mathlib, imports):
    data = source.read_bytes()
    geo = json.loads(Path(__file__).with_name("geometry.json").read_text())
    assert hashlib.sha256(data).hexdigest() == geo["source_sha256"]
    env = {key: os.environ[key] for key in ("HOME", "PATH") if key in os.environ}
    env["LEAN_PATH"] = str(imports.resolve())
    rows = []
    with tempfile.TemporaryDirectory() as temp:
        target = Path(temp) / "apt"
        target.touch(mode=0o700)
        for origin in (1659, 1660, 1669, 1670, 1690):
            wire = bytearray(data)
            offset = geo["pool_offset"] + origin
            wire[offset:offset + 12] = b"$ORIGIN/lib\0"
            struct.pack_into("<QQ", wire, geo["dynamic_slot"], 29, origin)
            target.write_bytes(wire)
            args = [lake.resolve(), "env", "lean", "--run", Path(__file__).with_name("InteriorPoolCheck.lean").resolve(),
                    source.resolve(), target, str(offset)]
            check = subprocess.run(args, cwd=mathlib, env=env, capture_output=True, text=True, check=True)
            fields = dict(item.split("=") for item in check.stdout.replace(";", "\n").splitlines())
            permitted = origin <= 1669
            assert set(fields) == {"packageClear", "roleClear", "symbolClear", "pathAndSymbols",
                                   "relocationNames", "relocationRows", "eager", "versions"}
            for k, v in fields.items():
                assert v == ("true" if permitted or k not in {"packageClear", "versions"} else "false")
            native = subprocess.run([target, "--version"], env={"LC_ALL": "C", "LD_BIND_NOW": "1"}, capture_output=True)
            assert native.returncode == (0 if permitted else 1)
            if not permitted:
                assert b"version" in native.stderr and b"not found" in native.stderr
            rows.append({"index": origin, "previous_byte": data[offset-1], "fields": fields,
                         "native_exit": native.returncode, "target_sha256": hashlib.sha256(wire).hexdigest()})
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "lake", "mathlib", "imports"):
        parser.add_argument(arg, type=Path)
    print(json.dumps(run(**vars(parser.parse_args())), indent=2))
