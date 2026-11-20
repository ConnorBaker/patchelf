"""Discriminate the ordinary writer's destination and chmod ordering on the fitted Nix CLI."""
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

exe, source, request, expected, output = map(Path, sys.argv[1:])
digest = lambda p: hashlib.file_digest(p.open('rb'), 'sha256').hexdigest()
before = digest(source)
wanted = digest(expected)
runs = []
with tempfile.TemporaryDirectory(prefix='fitting write ') as tmp:
    root = Path(tmp)
    tools = root / 'chmod control'
    tools.mkdir()
    chmod = tools / 'chmod'
    chmod.write_text('#!/bin/sh\necho rejected-on-purpose >&2\nexit 42\n')
    chmod.chmod(0o755)
    for case in ('new', 'existing', 'failed-chmod', 'failed-write'):
        dest = root / (case + ' with spaces')
        if case == 'existing':
            dest.write_bytes(b'destination sentinel')
            dest.chmod(0o640)
        if case == 'failed-write':
            dest = root / 'missing parent' / dest.name
        cmd = [str(exe.resolve()), '--set-rpath', request.read_text(), '--output', str(dest), str(source.resolve())]
        env = dict(os.environ)
        if case in ('existing', 'failed-chmod'):
            env['PATH'] = str(tools) + ':' + env.get('PATH', '')
        proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,umask=0o022)
        exists = dest.is_file()
        actual = digest(dest) if exists else None
        mode = stat.S_IMODE(dest.stat().st_mode) if exists else None
        assert (proc.returncode == 0) == (case in ('new','existing')), (case, proc.stderr)
        assert actual == (None if case == 'failed-write' else wanted), (case, actual)
        assert (mode == {'new':0o755,'existing':0o640,'failed-chmod':0o644,'failed-write':None}[case]), (case, mode)
        if case == 'failed-chmod':
            assert b'rejected-on-purpose' in proc.stderr, proc.stderr
        assert digest(source) == before
        runs.append(dict(case=case,exit=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode().replace(tmp,'<tmp>'),digest=actual,mode=None if mode is None else oct(mode)))
output.write_text(json.dumps(dict(binary=digest(exe),source=before,request=digest(request),outputs=runs),indent=2)+'\n')
