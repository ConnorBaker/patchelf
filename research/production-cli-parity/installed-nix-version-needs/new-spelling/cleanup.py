"""Challenge the stale hash independently of path lookup, then re-open the exact output."""
from client import native

import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

scanner, editor, lean, clean, work = map(lambda s: Path(s).resolve(),sys.argv[1:])
here = Path(__file__).resolve().parent
suite = json.loads(gzip.decompress((here.parent/"requests.json.gz").read_bytes()))
work.mkdir()
rows=[]
for name,meta in suite["sources"].items():
    src=Path(meta["path"])
    provider=Path(meta["provider"])
    basename=next(p for p in provider.parts if re.fullmatch("[a-z0-9]{32}-.+",p))
    old=meta["declared"]["path"].encode()
    first=old.index(basename[:32].encode())
    for label in ["fitting","plus-one","growing"]:
        run=clean/(name+"-"+label)
        ordinary=run/src.name
        raw=ordinary.read_bytes()
        # The target's first complete old spelling belongs to the preserved pool prefix.
        pos=raw.index(old+b"\0")+first
        assert raw[pos:pos+32]==basename[:32].encode()
        root=work/(name+"-"+label)
        root.mkdir()
        (root/"providers").symlink_to(run/"providers",target_is_directory=True)
        out=root/src.name
        altered=bytearray(raw)
        altered[pos]=ord("_")
        with out.open("xb") as f: f.write(altered)
        out.chmod(0o755)
        get=lambda *args:subprocess.run(args,text=True,capture_output=True,timeout=360)
        request=get(editor,"--print-rpath",ordinary)
        request.check_returncode()
        check=get(lean,"--run",here/"Check.lean",src,out,request.stdout.rstrip("\n"))
        scan=get(scanner,out,basename)
        scan.check_returncode()
        status, payload, via = native(out, name, provider, suite["sources"]["cli"]["path"])
        assert check.returncode == 0 and status == 0 and via
        assert (basename in scan.stdout.splitlines()) == (label == "growing")
        rows.append(dict(source=name,case=label,changed_offset=pos,emitted=hashlib.sha256(altered).hexdigest(),
                         source_count=raw.count(basename[:32].encode()),changed_count=altered.count(basename[:32].encode()),
                         nix_reference=basename in scan.stdout.splitlines(),changed_check=check.returncode,
                         native=status, stdout=payload, via_origin=via, detail=(check.stderr or check.stdout).strip()))
print(json.dumps(rows,indent=2))
