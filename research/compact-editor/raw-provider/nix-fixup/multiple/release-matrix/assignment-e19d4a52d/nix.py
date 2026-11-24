"""Replay the installed package matrix with the source-shared assignment release."""
import hashlib
from pathlib import Path

prior = Path(__file__).resolve().parent.parent / "name-ae6211e82/nix.py"
assert hashlib.sha256(prior.read_bytes()).hexdigest() == "55953faab9a5b19553f11fd6d0a14fb580497d87e5a204d662c6922685ecb2fd"
source = prior.read_text()
rebind = {
    "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b": "37f2143c2b71129c28c8e50921b9bcf5c097dbc4bd416bae5e3acda31d527b3a",
    "56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407": "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b",
    "8ae57fc4e893542eb4610213a53dd5c668075fd520fec8d78013798e1b97de86": "3c651955477ea63dd3bf9f00c5d3353feae9c06a520ed4ed4af31e6666a38808",
    "ae6211e8284d19e81bcae6da2c3ed45bfc964352": "e19d4a52d6578db1f74769b39f1a588e74f22c8a",
    "5738d9a6cb3bf873fc59cf5767314215174d5d77": "ae6211e8284d19e81bcae6da2c3ed45bfc964352",
}
for old, new in rebind.items():
    assert source.count(old) == 1
    source = source.replace(old, new)
exec(compile(source, str(prior), "exec"), {"__file__": str(prior), "__name__": "__main__"})
