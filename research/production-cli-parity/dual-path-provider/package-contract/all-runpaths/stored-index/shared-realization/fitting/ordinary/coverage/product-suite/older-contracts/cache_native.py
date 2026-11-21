"""Compare the eight actual REMOVE commands with the historical 027b outcomes."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import tempfile

editor, fixtures, expected, destination = map(Path, sys.argv[1:])
digest = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
cases = []
with tempfile.TemporaryDirectory() as tmp:
    for case in json.loads(expected.read_text()):
        original = fixtures/case['name']
        assert digest(original) == case['input']
        out = Path(tmp)/'out'
        sentinel = b'existing destination'
        out.write_bytes(sentinel)
        out.chmod(0o640)
        before = out.stat()
        result = subprocess.run([editor, *case['argv'][:3], out, original], capture_output=True)
        assert result.returncode == case['returncode'] and not result.stdout
        assert result.stderr.decode() == case['stderr']
        unchanged = out.read_bytes() == sentinel
        assert unchanged == case['sentinel_retained']
        if unchanged:
            assert (out.stat().st_mtime_ns, out.stat().st_mode) == (before.st_mtime_ns, before.st_mode)
        else:
            assert digest(out) == case['output']
        cases.append(dict(name=case['name'], input=digest(original), exit=result.returncode,
                          stderr=result.stderr.decode(), output=digest(out), unchanged=unchanged))
destination.write_text(json.dumps(cases,indent=2)+'\n')
