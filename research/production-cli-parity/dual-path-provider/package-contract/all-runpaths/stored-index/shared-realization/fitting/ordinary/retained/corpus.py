"""Apply the retained-source driver to every accepted original ordinary FORCE selector in the fixed corpus."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile

here=Path(__file__).resolve().parent
coverage=here.parent/"coverage"
files=json.loads((coverage/"results.json").read_bytes())["files"]
admission=json.loads((coverage/"admission.json").read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def check(pair):
    f,a=pair; src=Path(f["path"])
    assert sha(src)==a["file_sha256"]
    with tempfile.TemporaryDirectory(prefix="ordinary-retained-corpus-") as tmp:
        out=Path(tmp)/"output"
        out.write_bytes(b"sentinel")
        cp=sp.run([Path(sys.argv[1]).resolve()/"lean","--run",here/"VerifyRetained.lean",src,"$ORIGIN/../lib",out],capture_output=True)
        assert sha(src)==a["file_sha256"]
        row={"original":a["file_sha256"],"file":src.name,"canonical":a["canonical"],"ingress":a["ingress"]}
        if cp.returncode==0:
            assert a["native_bytes"] and sha(out)==a["candidate_sha256"]
            row.update(retained="accepted",output=sha(out))
        else:
            assert out.read_bytes()==b"sentinel",src
            row["retained"]=cp.stderr.decode().removeprefix("uncaught exception: ").strip()
        return row

with ThreadPoolExecutor(2) as pool:
    result=list(pool.map(check,(p for p in zip(files,admission,strict=True) if p[1]["canonical"]=="eligible")))
print(json.dumps(result,indent=2))
