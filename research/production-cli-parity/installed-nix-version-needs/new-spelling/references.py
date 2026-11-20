"""Probe the package's replaced provider with the real read-only Nix reference scanner."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import stat
import subprocess
import sys

scanner, run = map(lambda value: Path(value).resolve(), sys.argv[1:])
sources = json.loads(gzip.decompress((Path(__file__).resolve().parent.parent/"requests.json.gz").read_bytes()))["sources"]
rows = []
for key, item in sources.items():
    origin = Path(item["path"])
    base = next(part for part in Path(item["provider"]).parts if re.fullmatch("[a-z0-9]{32}-.+",part))
    for label in ("original","fitting","minus-one","equal","plus-one","growing"):
        file = origin if label=="original" else run/(key+"-"+label)/origin.name
        if not stat.S_ISREG(file.lstat().st_mode):
            raise ValueError(f"expected a regular NAR node for {file}")
        data = file.read_bytes()
        result = subprocess.check_output([scanner,file,base],text=True).splitlines()
        rows.append(dict(source=key,case=label,provider=base,hash_occurrences=data.count(base[:32].encode()),
                         nix_reference=base in result,sha256=hashlib.sha256(data).hexdigest()))
print(json.dumps(dict(scanner=hashlib.sha256(scanner.read_bytes()).hexdigest(),cases=rows),indent=2))
