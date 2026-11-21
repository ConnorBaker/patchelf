"""Verify the cold replay's Git inputs with no SDK or native executable."""
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ledger = json.loads(gzip.decompress(Path(__file__).with_name("branch-inputs.json.gz").read_bytes()))
repo = Path(sys.argv[1])
for key, (oid, digest) in ledger["gitReads"].items():
    resolved = subprocess.check_output(["git", "-C", repo, "rev-parse", "--verify", key], text=True).strip()
    data = subprocess.check_output(["git", "-C", repo, "cat-file", "blob", resolved])
    if resolved != oid or hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Input changed: {key}")
print(f'{len(ledger["gitReads"])} source and support blobs verified')
