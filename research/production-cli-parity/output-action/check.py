"""Run the POSIX publication controls with a built production binary and its fixture."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mode(path):
    return format(stat.S_IMODE(path.stat().st_mode), "04o")


def check(binary, fixture, work, requested="/proof"):
    source = work / "input.elf"
    shutil.copyfile(fixture, source)
    original = digest(source)
    request = ["--set-rpath", requested, "--output"]

    def run(args, **kwargs):
        return subprocess.run([str(binary), *args], cwd=work, capture_output=True,
                              umask=0o022, **kwargs)

    fresh = work / "new.elf"
    existing = work / "existing.elf"
    existing.write_bytes(b"previous file contents")
    existing.chmod(0o604)
    for dest in [fresh, existing]:
        run([*request, dest.name, source.name], check=True)
    assert fresh.read_bytes() == existing.read_bytes()
    assert mode(existing) == "0604" and mode(fresh) == "0755"
    assert run(["--print-rpath", fresh.name], check=True).stdout == requested.encode() + b"\n"
    assert digest(fresh) != original

    copy = work / "equal.elf"
    run(["--output", copy.name, source.name], check=True)
    assert copy.read_bytes() == source.read_bytes() and mode(copy) == "0755"

    # Make the final external command fail deterministically after writeBinFile returns.
    commands = work / "commands"
    commands.mkdir()
    chmod = commands / "chmod"
    chmod.write_text("#!/bin/sh\necho forced-chmod-failure >&2\nexit 7\n")
    chmod.chmod(0o755)
    partial = work / "post-write-error.elf"
    failed = run([*request, partial.name, source.name],
                 env={**os.environ, "PATH": str(commands)})
    assert failed.returncode == 1 and b"forced-chmod-failure" in failed.stderr
    assert partial.read_bytes() == fresh.read_bytes() and mode(partial) == "0644"
    assert digest(source) == original == digest(fixture)
    return {"input_sha256": original, "requested_utf8": requested, "umask": "0022",
            "binary_sha256": digest(binary), "changed_output_sha256": digest(fresh),
            "existing_mode": mode(existing), "fresh_mode": mode(fresh),
            "unchanged_copy_sha256": digest(copy), "post_write_error_exit": failed.returncode,
            "post_write_error_mode": mode(partial), "post_write_error_sha256": digest(partial)}


if __name__ == "__main__":
    binary, fixture = map(lambda arg: Path(arg).resolve(strict=True), sys.argv[1:3])
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(binary, fixture, Path(directory), *sys.argv[3:]), indent=2))
