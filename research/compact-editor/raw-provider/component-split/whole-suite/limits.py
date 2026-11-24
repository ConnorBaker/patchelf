"""Repeat the two saved non-split property failures through normal --output publication."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

source_dir = Path(__file__).resolve().parents[1]
cases = json.loads(gzip.decompress((source_dir / 'receipt.json.gz').read_bytes()))['same_failing_inputs']
rows = []
with tempfile.TemporaryDirectory() as scratch:
    for case, spec in cases.items():
        src = Path(scratch, 'original')
        src.write_bytes(gzip.decompress((source_dir / f'case-{case}.elf.gz').read_bytes()))
        assert hashlib.sha256(src.read_bytes()).hexdigest() == spec['source']
        for i, name in enumerate(sys.argv[1:]):
            tool, out = Path(name).resolve(), Path(scratch, 'output')
            out.write_bytes(b'untouched destination')
            out.chmod(0o640)
            p = subprocess.run([tool, *spec['args'], '--output', out, src], capture_output=True)
            path = subprocess.check_output([tool, '--print-rpath', out]).decode() if p.returncode == 0 else None
            if i == 0:
                old = subprocess.check_output([tool, '--print-rpath', src]).decode().rstrip('\n')
                expected = spec['args'][1] if spec['args'][0] == '--set-rpath' else old + ':' + spec['args'][1]
                assert path == expected + '\n'
            else:
                assert p.returncode and out.read_bytes() == b'untouched destination' and out.stat().st_mode & 0o777 == 0o640
            assert hashlib.sha256(src.read_bytes()).hexdigest() == spec['source']
            rows.append(dict(case=case, tool=tool.name, operand=spec['args'], rc=p.returncode,
                             stdout=p.stdout.decode(), stderr=p.stderr.decode(), readback=path,
                             out_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
                             mode=oct(out.stat().st_mode & 0o777)))
print(json.dumps(rows, indent=2))
