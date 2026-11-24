"""Measure two-input SET-OS-ABI publication order and explicit-output admission."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile

STAMP = 946684800000000000


def metadata(path):
    if not path.exists():
        return None
    info = path.stat()
    return {
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "size": info.st_size,
        "mode": oct(stat.S_IMODE(info.st_mode)),
        "inode": info.st_ino,
        "mtime_ns": info.st_mtime_ns,
    }


def run(argv):
    env = {
        k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "PATCHELF_DEBUG", "LD_PRELOAD")
    }
    p = subprocess.run(argv, text=True, capture_output=True, env={**env, "LC_ALL": "C"})
    return {"status": p.returncode, "stdout": p.stdout, "stderr": p.stderr}


def one(editor, base, bad_kind, bad_first, explicit):
    root = base / "package"
    lib = root / "lib"
    lib.mkdir(parents=True)
    app = root / "program"
    shutil.copy2(base / "app.full", app)
    shutil.copy2(base / "dso.full", lib / "liboutput-example.so.1")
    bad = root / ("object.o" if bad_kind == "ET_REL" else "missing-file")
    if bad_kind == "ET_REL":
        shutil.copy2(base / "object.o", bad)
    dest = base / "destination"
    dest.write_bytes(b"existing destination\n")
    paths = [app, bad, dest]
    for path in paths:
        if path.exists():
            os.utime(path, ns=(STAMP, STAMP))
    initial = app.read_bytes()
    before = [metadata(path) for path in paths]
    trace = base / "opens.log"
    pair = [bad, app] if bad_first else [app, bad]
    argv = [editor, "--set-os-abi", "linux", *(["--output", dest] if explicit else []), *pair]
    cmd = run(["strace", "-f", "-qq", "-s", "4096", "-o", trace, "-e", "trace=openat,openat2,newfstatat,statx,faccessat", *argv])
    after = [metadata(path) for path in paths]
    published_byte = app.read_bytes()[7]
    events = [
        line for line in trace.read_text().splitlines() if any('"' + str(p) + '"' in line for p in paths)
    ]
    expected_change = not explicit and not bad_first
    assert cmd["status"] == 1 and cmd["stdout"] == "", cmd
    assert after[1:] == before[1:] and before[0]["inode"] == after[0]["inode"]
    if expected_change:
        assert app.read_bytes() == initial[:7] + b"\x03" + initial[8:] and after[0]["mtime_ns"] != STAMP
    else:
        assert before[0] == after[0] and app.read_bytes() == initial
    if explicit:
        assert not events and "single input file" in cmd["stderr"], (cmd, events)
    else:

        def with_path(path):
            return [line for line in events if '"' + str(path) + '"' in line]

        opens = [line for line in with_path(app) if "openat" in line]
        assert bool(opens) == expected_change and with_path(bad), events
        if expected_change:
            assert len(opens) >= 2 and "O_RDONLY" in opens[0] and "O_WRONLY" in opens[-1]
            assert events.index(opens[-1]) < events.index(with_path(bad)[0])
    moved = base / "relocated"
    root.rename(moved)
    process = run([moved / app.name])
    assert (process["status"], process["stdout"]) == (0, "provider 73\n")
    (moved / "lib/liboutput-example.so.1").rename(moved / "lib/away")
    miss = run([moved / app.name])
    assert miss["status"] == 127 and "liboutput-example.so.1" in miss["stderr"]
    shutil.rmtree(moved)
    return {
        "editor": metadata(editor)["sha256"],
        "bad": bad_kind,
        "bad_first": bad_first,
        "explicit_output": explicit,
        "argv": [str(a) for a in argv[1:]],
        "command": cmd,
        "paths": ["program", bad.name, "destination"],
        "before": before,
        "after": after,
        "abi_bytes": [initial[7], published_byte],
        "file_calls": events,
        "moved": process,
        "withdrawn": miss,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("editors", type=Path, nargs="+")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-input-order-") as tmp:
        work = Path(tmp)
        subprocess.run(["sh", Path(__file__).with_name("fixtures.sh")], cwd=work, check=True)
        rows = [
            one(editor.resolve(), work, bad, first, explicit)
            for editor in args.editors
            for bad in ("ET_REL", "missing")
            for first in (False, True)
            for explicit in (False, True)
        ]
        args.receipt.write_text(json.dumps(rows, indent=2).replace(tmp, "<work>") + "\n")
