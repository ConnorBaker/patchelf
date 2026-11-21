"""Reconstruct the two observed Nix Bash ELFs from the original and pinned upstream editor."""
import hashlib, pathlib, struct, subprocess, sys
sys.dont_write_bytecode = True
repo = pathlib.Path(__file__).resolve().parents[5]
sys.path.insert(0, str(repo/'research/production-cli-parity/dual-path-provider'))
from installed_bash import ORIGINAL, NEW, dynamic
original, cpp, directory = map(lambda x: pathlib.Path(x).resolve(), sys.argv[1:])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(original) == ORIGINAL and sha(cpp) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
directory.mkdir()
b = bytearray(original.read_bytes())
rows, _ = dynamic(b)
stop = next(i for i,r in enumerate(rows) if r[1] == 0)
assert rows[stop+1][1] == 0
struct.pack_into('<qQ', b, rows[stop][0], 29, next(r[2] for r in rows if r[1] == 29))
duplicate, before, after = (directory/p for p in ['duplicate','after-set','after-set.out'])
duplicate.write_bytes(b)
for cmd in [[cpp,'--set-rpath',NEW,'--output',before,duplicate],
            [cpp,'--force-rpath','--set-rpath',NEW,'--output',after,before]]:
    subprocess.run(cmd,check=True)
assert sha(before) == 'f03991fe39046b1fa6769773433ac103bcef0c71a25fe661fa99bd352f41041f'
assert sha(after) == '9d16ba9a31bed0c754902463e6d339a7b6a5b407fc8393d73717360ced95fb01'
