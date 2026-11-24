"""Emit the proof model from the two pinned ordinary Main sources."""
import hashlib
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = 'ea763fbe1088cdc9c5f1f6fb79c147fe8d83627f1184f767e8bd97341228620d'
CANDIDATE = '2ee1f5e5147e24fd084a7cbe3f2da3ca1dd74c84b86856dc40141d2c484a35ee'
SWITCHES = {
    'printAbi': '--print-os-abi', 'printSoname': '--print-soname',
    'printStack': '--print-execstack', 'printNeeded': '--print-needed',
    'removePath': '--remove-rpath', 'addDebug': '--add-debug-tag',
}

def pinned(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'unexpected source digest for {path}')
    return data.decode()

def adapted_parser(source):
    start = source.index('private def options (c : Command)')
    stop = source.index('private def line ', start)
    text = source[start:stop].replace('options', 'lifted')
    for field, spelling in SWITCHES.items():
        old = '{c with '+field+' := true}'
        new = '{c with switches := c.switches.insert "'+spelling+'"}'
        assert text.count(old) == 1
        text = text.replace(old, new)
    return text

if __name__ == '__main__':
    base, candidate = map(Path, sys.argv[1:])
    old = pinned(base, BASE)
    new = pinned(candidate, CANDIDATE)
    print('import Batteries.Lean.LawfulMonad')
    print(new)
    print(subprocess.check_output([sys.executable, HERE.parent/'transport/fields.py', base, candidate], text=True))
    print(adapted_parser(old))
    print((HERE/'Projection.lean.in').read_text())
    print('#print axioms projectParser')
    print((HERE.parent/'control-flow/Flow.lean.in').read_text())
    print((HERE/'Argv.lean.in').read_text())
    print('#print axioms argvMeaning')
    print('#print axioms argvFromEveryLegacyCommand')
    print(subprocess.check_output([sys.executable, HERE.parent/'proofs/editing.py', base, candidate], text=True))
    print((HERE.parent/'proofs/PrintTransport.lean.in').read_text())
    print((HERE/'Public.lean.in').read_text())
