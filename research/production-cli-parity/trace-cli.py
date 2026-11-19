#!/usr/bin/python3
# replay tracer for ordinary patchelf ELF transformation requests
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def inputs(argv, directory):
    result = {}
    for arg in argv:
        path = Path(arg)
        try:
            if not path.is_file():
                continue
            with path.open("rb") as source:
                if source.read(4) != b"\x7fELF":
                    continue
                source.seek(0)
                digest = hashlib.file_digest(source, "sha256").hexdigest()
        except OSError:
            # A long literal flag value may exceed the filesystem path limit.
            continue
        result[arg] = digest
        output = directory / digest
        if path.stat().st_size <= 4 * 1024 * 1024 and not output.exists():
            shutil.copyfile(path, output)
    return result


argv = sys.argv[1:]
resolved = []
for arg in argv:
    try:
        is_self = os.path.samefile(arg, sys.argv[0])
    except OSError:
        is_self = False
    resolved.append(os.environ["TRACE_EXE"] if is_self else arg)
objects = Path(os.environ["TRACE_OBJECTS"])
before = inputs(resolved, objects)
rc = subprocess.run([os.environ["TRACE_EXE"], *resolved]).returncode
record = dict(case=os.environ["TRACE_CASE"], cwd=os.getcwd(), argv=argv, resolved_argv=resolved, elf_before=before, exit=rc)
with open(os.environ["TRACE_LOG"], "a") as log:
    print(json.dumps(record), file=log)
sys.exit(rc if rc >= 0 else 128 - rc)
