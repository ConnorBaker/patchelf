"""Replay the exact editor and a selective stderr failure in the public argument handler."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from fixture import original, sampled


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("sdk", type=Path, help="pinned Lean bin directory")
    parser.add_argument("lib", type=Path, help="verified 599 production module prefix")
    parser.add_argument("editor", type=Path, help="599 executable or its .zst archive")
    args = parser.parse_args()
    lean = args.sdk.resolve() / "lean"
    driver = Path(__file__).with_name("RootOuter.lean").resolve()
    with tempfile.TemporaryDirectory(prefix="patchelf-class-outer-") as scratch:
        stage = Path(scratch)
        src = stage / "source.so"
        src.write_bytes(sampled(original()))
        editor = args.editor.resolve()
        if editor.suffix == ".zst":
            archive = editor
            editor = stage / "patchelf"
            with editor.open("wb") as out:
                subprocess.run(["zstd", "-dq", "-c", archive], stdout=out, check=True)
            editor.chmod(0o700)
        assert digest(editor) == "671540d7e91606f62a24098aa30b87bc8998a64d108d6c86b23e89d2d594d3e3"
        expected = "857050411ef99f5a234ae542ab0c4bcb9058cab27f525dae31f61f1bef0807ed"
        result = []
        for mode, debug, existing in [("native", True, False), ("selective", False, False),
                                      ("selective", True, False), ("selective", True, True)]:
            dest = stage / f"output-{len(result)}"
            if existing:
                dest.write_bytes(b"existing destination\n")
                dest.chmod(0o640)
            previous = dest.stat() if existing else None
            env = dict(os.environ, LEAN_PATH=str(args.lib.resolve()))
            env.pop("PATCHELF_DEBUG", None)
            if debug:
                env["PATCHELF_DEBUG"] = "1"
            command = ([editor, "--force-rpath", "--set-rpath", "Z", "--output", dest, src]
                       if mode == "native" else [lean, "--run", driver, src, dest])
            run = subprocess.run(command, capture_output=True, env=env, text=True, check=False)
            message = run.stderr.replace(str(src), "SOURCE")
            fail = mode == "selective" and debug
            assert run.returncode == int(fail), (command, run.returncode, message)
            assert ("processing SOURCE" in message) == debug, message
            assert ("using class-indexed DYNAMIC path realization" in message) == (debug and not fail), message
            assert ("patchelf:" in message and "no space left on device" in message) == fail, message
            if fail:
                assert dest.exists() == existing
                if existing:
                    assert dest.read_bytes() == b"existing destination\n"
                    assert (dest.stat().st_ino, dest.stat().st_mode, dest.stat().st_mtime_ns) == (
                        previous.st_ino, previous.st_mode, previous.st_mtime_ns)
            else:
                assert digest(dest) == expected
            result.append(dict(mode=mode, debug=debug, preexisting=existing, status=run.returncode,
                               stderr=message.splitlines(), destination_sha256=digest(dest) if dest.exists() else None))
        assert digest(src) == "b3864439976fa885f4506a7613b1da6fe24b934fdc580b3d812eb54fa3f55162"
        print(json.dumps(dict(source_sha256=digest(src), native_sha256=digest(editor), cases=result), indent=2))


if __name__ == "__main__":
    main()
