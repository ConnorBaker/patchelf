"""Check a runtime-note-aware editor on the immutable two-store replay fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from replay import notes


def digest(path):
    return hashlib.file_digest(path.open("rb"), "sha256").hexdigest()


def verify(tool, fixture, loader, libc):
    previous = json.loads((fixture / "result.json").read_text())
    assert digest(loader) == previous["tools"]["loader"]
    assert digest(libc / "libc.so.6") == previous["libc"]
    store = Path(next(r["runpath"] for r in previous["rows"] if r["action"] == "path"))
    first = Path(previous["before"]["provider"]).parent
    cases = [
        ("hidden", ("--set-rpath", store), "libalias.so", store, 88),
        ("hidden", ("--set-rpath", store, "--replace-needed", "libalias.so", "libmark.so"), "libmark.so", store, 91),
        ("hidden", ("--replace-needed", "libalias.so", "libmark.so"), "libmark.so", first, 37),
        ("rebuild-hidden-C", ("--set-rpath", str(store) + ":" + str(store)), None, None, None),
        ("rebuild-hidden-C", ("--replace-needed", "libmark.so", "libalias.so"), None, None, None),
        ("rebuild-hidden-C", ("--remove-rpath",), None, None, None),
    ]
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        shutil.copy2(fixture / "app", base / "app")
        target = base / "librequest.so"
        for source, args, lib, directory, value in cases:
            original = fixture / source
            initial = digest(original)
            assert len(notes(original.read_bytes())) == (1 if source == "hidden" else 2)
            target.write_bytes(b"unchanged destination")
            edit = subprocess.run([tool, *args, "--output", target, original], capture_output=True, timeout=20)
            assert digest(original) == initial
            row = {"source": initial, "arguments": list(map(str, args)), "exit": edit.returncode}
            if lib is None:
                assert edit.returncode and b"single runtime cache note" in edit.stderr
                assert target.read_bytes() == b"unchanged destination"
                row["sentinel_preserved"] = True
            else:
                assert edit.returncode == 0, edit.stderr
                observed = subprocess.run([loader, "--inhibit-cache", "--library-path", libc, base / "app"],
                                          env={"LC_ALL": "C"}, capture_output=True, text=True, timeout=15, check=True)
                assert observed.stdout.splitlines() == [str(value), str(directory / lib)]
                assert digest(directory / lib) == previous["providers"][str(directory / lib)]
                row.update(output=digest(target), provider=str(directory / lib), marker=value,
                           mapped_notes=len(notes(target.read_bytes())))
            results.append(row)
    return {"tool": digest(tool), "loader": digest(loader), "results": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("tool", "fixture", "loader", "libc"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.tool.resolve(), args.fixture.resolve(), args.loader.resolve(), args.libc.resolve()), indent=2))
