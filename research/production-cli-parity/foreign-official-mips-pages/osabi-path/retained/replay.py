"""Reproduce on Linux using pinned f400 native and the 67eb Lean library on LEAN_PATH."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

from fixtures import make

p = argparse.ArgumentParser()
p.add_argument("f400_zst", type=Path)
p.add_argument("--lean", default="lean")
args = p.parse_args()
here = Path(__file__).resolve().parent
parent = here.parent / "replay.py"
ns = {"__file__": str(parent)}
exec(parent.read_text().split("p=argparse.ArgumentParser()")[0], ns)
b = bytearray(gzip.decompress(ns["git"]("471decca", ns["root"]+"version-filename-origin/source.gz")))
b[772:780] = bytes.fromhex("01000000cd000000")
assert ns["sha"](b) == "763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea"
split = ns["prepare"]["prepare"](b,"split-order")
assert ns["sha"](split) == "0d0c4e710fb76faf69162806c5e87058295869c57c3d980d771eb6093b983f51"
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    (d/"split").write_bytes(split)
    with tempfile.TemporaryFile() as f:
        subprocess.run(["zstd","-dqc",args.f400_zst],stdout=f,check=True)
        f.seek(0)
        assert hashlib.file_digest(f,"sha256").hexdigest() == "9dd83a9b984a37dd32a8ead175d4e5bd6e405da4a9c9d382165d7483ace3a54f"
        os.fchmod(f.fileno(),0o700)
        ro=os.open(f"/proc/self/fd/{f.fileno()}",os.O_RDONLY)
    try:
        for offset in [7,8]:
            key=f"at{offset}"; src=d/key; stage=d/(key+"-staged"); final=d/(key+"-final")
            src.write_bytes(make(split,offset))
            for a,b,flags in [(src,stage,["--set-os-abi","Linux"]),(stage,final,["--set-rpath","/nonexistent"])]:
                subprocess.run([f"/proc/self/fd/{ro}",*flags,"--output",b,a],pass_fds=[ro],check=True)
            text=subprocess.check_output([args.lean,"-DwarningAsError=true","--run",here/"Probe.lean",src,stage,final,d/"out"],text=True)
            assert text == (here/(key+".log")).read_text(),key
    finally:
        os.close(ro)
    text=subprocess.check_output([args.lean,"-DwarningAsError=true","--run",here/"Order.lean",d/"split",d/"out"],text=True)
    assert text == (here/"order.log").read_text(),text
