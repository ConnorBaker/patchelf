"""Inspect an existing paired cache-erasure grid from the original request specification."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
grid, reference, scanner, out, source_packet = map(Path, sys.argv[1:])
sys.path.insert(0, str(source_packet / "new-spelling"))
from client import native

out.mkdir()
sources = json.loads(gzip.decompress((source_packet / "requests.json.gz").read_bytes()))["sources"]
result = {}
for role, spec in sources.items():
    provider = Path(spec["provider"])
    key = provider.relative_to("/nix/store").parts[0]
    for spelling in ("cached", "marked"):
        for mode in ("plain", "force"):
            ident = f"{role}-{spelling}-{mode}"
            data = (grid / (ident+".out")).read_bytes()
            cpp = (grid / (ident+".cpp")).read_bytes()
            location = out / ident
            location.mkdir()
            providers = location / "providers"
            providers.mkdir()
            (providers / provider.name).symlink_to(provider)
            f = location / Path(spec["path"]).name
            shutil.copyfile(grid / (ident+".out"), f)
            f.chmod(0o755)
            tag = "RPATH" if mode == "force" else "RUNPATH"
            markers = int((grid/(role+".marker")).read_text())
            tags = [n for n in ("RPATH","RUNPATH") if f"({n})" in subprocess.check_output(["readelf","-dW",f],text=True)]
            result[ident] = dict(sha256=hashlib.sha256(data).hexdigest(), cppSHA256=hashlib.sha256(cpp).hexdigest(),
                sameBytes=data == cpp, tags=tags, expectedTag=tag, marker=data[markers],
                getter=subprocess.check_output([reference,"--print-rpath",f],text=True).rstrip("\n"),
                rawKeyOccurrences=data.count(key[:32].encode()),
                electedKey=key in subprocess.check_output([scanner,f,key],text=True).splitlines(),
                native=native(f,role,provider,Path(sources["cli"]["path"])))
print(json.dumps(result,indent=2))
