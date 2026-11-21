"""Run the conventional dispatcher with the coupled solver on the 106 priority controls."""
from argparse import ArgumentParser
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

args=ArgumentParser(description=__doc__)
args.add_argument("candidate",type=Path)
args.add_argument("fixture",type=Path)
opt=args.parse_args()
digest=lambda b: sha256(b).hexdigest()
with opt.candidate.open("rb") as file:
    from hashlib import file_digest
    assert file_digest(file,"sha256").hexdigest()=="ad0781fb1315bb899cef974e1f61c2e2c4db4eadb9b50993011198389d555a25"
with gzip.open(Path(__file__).with_name("cases.json.gz"),"rt") as file:
    cases=json.load(file)
with tarfile.open(opt.fixture) as kit:
    original=kit.extractfile("one").read()
counts=Counter()
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    for name,shape in cases["source"].items():
        data=bytearray(original)
        for i,encoded in shape["changes"]:
            raw=bytes.fromhex(encoded)
            data[i:i+len(raw)]=raw
        assert digest(data)==shape["sha"]
        (work/name).write_bytes(data)
    for case in cases["runs"]:
        src=work/case["source"]
        dst=work/"output-file"
        dst.write_bytes(b"SENTINEL")
        dst.chmod(0o640)
        proc=subprocess.run([opt.candidate,*case["args"],"--output",dst,src],capture_output=True)
        assert digest(src.read_bytes())==cases["source"][case["source"]]["sha"]
        old=case["old"]
        equal=proc.returncode==old[0] and digest(dst.read_bytes())==old[2] and dst.stat().st_mode&511==old[3]
        counts[case["group"],"same" if equal else "changed"]+=1
        if not equal:
            print(case["group"],case["label"],"old",old[0],old[2],"current",proc.returncode,digest(dst.read_bytes()))
    print(sorted(counts.items()))
