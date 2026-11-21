"""Compare replaced-section clobbering with old search-path scrubbing upstream."""
from argparse import ArgumentParser
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

parser=ArgumentParser(description=__doc__)
parser.add_argument("editor", type=Path)
parser.add_argument("fixture", type=Path)
args=parser.parse_args()
assert sha256(args.editor.read_bytes()).hexdigest()=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
with gzip.open(Path(__file__).with_name("cases.json.gz"),"rt") as data:
    cases=json.load(data)
with tarfile.open(args.fixture) as kit:
    original=kit.extractfile("one").read()
rows=[r for r in cases["runs"] if r["group"]=="store"]
store_hash=b"0123456789abcdfghijklmnpqrsvwxyz"
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    for r in rows:
        data=bytearray(original)
        source=cases["source"][r["source"]]
        for i,encoding in source["changes"]:
            value=bytes.fromhex(encoding)
            data[i:i+len(value)]=value
        assert sha256(data).hexdigest()==source["sha"]
        src=work/"src"
        src.write_bytes(data)
        results=[]
        for options in [[],["--no-clobber-old-sections"]]:
            dst=work/"out"
            result=subprocess.run([args.editor,*options,*r["args"],"--output",dst,src],capture_output=True)
            assert result.returncode==0 and src.read_bytes()==data
            results.append(dst.read_bytes())
        plain,retain=results
        assert sha256(plain).hexdigest()==r["upstream"][0]
        assert len(plain)==len(retain)
        diff=[(a,b) for a,b in zip(plain,retain,strict=True) if a!=b]
        assert diff and all(a==ord("Z") for a,_ in diff)
        print(r["label"],"changed bytes",len(diff),"equal",plain==retain,"hash counts",plain.count(store_hash),retain.count(store_hash),
              "Z bytes",plain.count(b"Z"),retain.count(b"Z"))
