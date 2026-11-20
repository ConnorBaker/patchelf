"""Check which bytes of an old path must survive fitting on the cached DSO."""
import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path

from compare_cache import LEAN_EDITOR, digest, inspected


def check(fixtures, editor):
    assert digest(editor) == LEAN_EDITOR
    source = fixtures / "cached-consumer.so"
    original = digest(source)
    old = b"$ORIGIN\0"
    data = source.read_bytes()
    positions = [i for i in range(len(data)) if data.startswith(old, i)]
    assert positions == [684, 131108]
    with tempfile.TemporaryDirectory(prefix="patchelf-cleanup-prefix-") as scratch:
        work = Path(scratch)
        requests = [".", "$", "$O"]
        for request in requests:
            directory = work / request
            directory.mkdir(exist_ok=True)
            shutil.copyfile(fixtures / "libprovider.so", directory / "libprovider.so")
        for path in requests:
            for flags, tag in [([], "RUNPATH"), (["--force-rpath"], "RPATH")]:
                out = work / "consumer.so"
                subprocess.run([editor, *flags, "--set-rpath", path, "--output", out, source], check=True)
                view = inspected(out, work / path / "libprovider.so")
                assert (view["path"], view["tag"], view["cache"]) == (path, tag, False)
                result = out.read_bytes()
                live, cache = (result[pos:pos + len(old)] for pos in positions)
                padding = len(old) - len(path) - 2
                assert live == path.encode() + b"\0" + b"X" * padding + b"\0"
                assert cache == bytes(len(old))
                print(path, tag, live.hex(), cache.hex(), view["native"], view["sha256"])
    assert digest(source) == original


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("editor", type=Path)
    args = parser.parse_args()
    check(args.fixtures.resolve(), args.editor.resolve())
