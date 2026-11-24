"""Compare the real kernel's sectionless package after in-place and explicit ABI edits."""

import hashlib
import json
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile


def h(data):
    return hashlib.sha256(data).hexdigest()


def run(argv):
    p = subprocess.run(argv, capture_output=True, text=True)
    return {"status": p.returncode, "stdout": p.stdout, "stderr": p.stderr}


def measure(tools, stage):
    home = stage / "fixtures"
    home.mkdir()
    subprocess.run(["sh", Path(__file__).with_name("fixtures.sh")], cwd=home, check=True)
    results = []
    for exe in tools:
        for shape in ("sectionless", "full"):
            source = home / ("app." + shape)
            raw = source.read_bytes()
            assert raw[7] == 0
            for label, options, disposition in (
                ("set", [], "in-place"),
                ("set-explicit", [], "copy"),
                ("set-same-name", [], "same"),
                ("print-set", ["--print-os-abi"], "in-place"),
                ("print-set-explicit", ["--print-os-abi"], "copy"),
                ("no-sort", ["--no-sort", "--print-os-abi"], "copy"),
                ("page-size", ["--page-size", "4096", "--print-os-abi"], "copy"),
                ("two-queries", ["--print-os-abi", "--print-needed"], "copy"),
            ):
                root = stage / "build"
                root.mkdir()
                lib = root / "lib"
                lib.mkdir()
                shutil.copy2(home / ("dso." + shape), lib / "liboutput-example.so.1")
                src = root / "app"
                shutil.copy2(source, src)
                dest = root / "copied" if disposition == "copy" else src
                if disposition == "copy":
                    dest.write_bytes(b"sentinel")
                    dest.chmod(0o750)
                before_data = dest.read_bytes()
                os.utime(dest, ns=(946684800000000000, 946684800000000000))
                before = dest.stat()
                args = [exe, *options, "--set-os-abi", "linux"]
                if disposition != "in-place":
                    args += ["--output", dest]
                command = run([*args, src])
                after = dest.stat()
                actual = dest.read_bytes()
                row = {
                    "editor": exe.name,
                    "editor_sha256": h(exe.read_bytes()),
                    "shape": shape,
                    "case": label,
                    "disposition": disposition,
                    "options": options,
                    "command": command,
                    "destination_sha256": h(actual),
                    "inode_preserved": after.st_ino == before.st_ino,
                    "mtime_changed": after.st_mtime_ns != before.st_mtime_ns,
                }
                if command["status"]:
                    assert actual == before_data and before.st_mtime_ns == after.st_mtime_ns, row
                else:
                    assert actual == raw[:7] + b"\x03" + raw[8:], row
                if disposition == "copy":
                    assert src.read_bytes() == raw
                moved = stage / "moved"
                root.rename(moved)
                # A refusal tests the preserved original; a success tests exactly the emitted image.
                app = moved / (src.name if command["status"] else dest.name)
                use = run([app])
                assert use["status"] == 0 and use["stdout"] == "provider 73\n", row
                (moved / "lib/liboutput-example.so.1").rename(moved / "lib/away")
                miss = run([app])
                assert miss["status"] == 127 and "liboutput-example.so.1" in miss["stderr"], row
                row.update(ran=app.name, moved=use, withdrawn=miss)
                results.append(row)
                shutil.rmtree(moved)
    return results


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gnu-abi-output-") as tmp:
        records = measure([Path(a).resolve() for a in sys.argv[2:]], Path(tmp))
        Path(sys.argv[1]).write_text(json.dumps(records, indent=2).replace(tmp, "<work>") + "\n")
