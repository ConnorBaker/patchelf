"""Compare generated module C for both formulations without building a native executable."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

sdk,base=map(lambda s:Path(s).resolve(),sys.argv[1:3])
here=Path(__file__).resolve().parent
source=Path("Patchelf/Elf/PathIndexAssignments.lean")
assert hashlib.sha256((base/source).read_bytes()).hexdigest()=="996a60466354e7b0588d5e087c7ddb80cd3e49c04159ad6f577967b2258b910a"
hashes=["28ef59d6141f5bc7ef63179fc7657b94729b39ddfb52bd12a8e8ef41daa075aa",
        "f44af339a0c9083a0fc715f6f2e0b2255e8799c5a2093dc06b6765911f2f2f51",
        "28ef59d6141f5bc7ef63179fc7657b94729b39ddfb52bd12a8e8ef41daa075aa"]
with tempfile.TemporaryDirectory(prefix="cross-index-c-") as t:
    w=Path(t);f=w/source;f.parent.mkdir(parents=True)
    units=[]
    for patch,wanted in zip([None,"core.patch","proofs-only.patch"],hashes):
        shutil.copyfile(base/source,f)
        if patch:sp.run(["patch","-sp1","-i",here/patch],cwd=w,check=True)
        sp.run([sdk/"lean","-j1","-DmaxHeartbeats=200000","-DwarningAsError=true","-c","module.c",source],cwd=w,env=os.environ|{"LEAN_PATH":str(base)},check=True)
        code=(w/"module.c").read_bytes()
        assert hashlib.sha256(code).hexdigest()==wanted
        symbols={}
        for symbol in ("chooseImpl","prepare"):
            start=code.index(("LEAN_EXPORT lean_object* l_Patchelf_Elf_ClassView_PathIndex_"+symbol+"(lean_object* x_1").encode())
            end=code.index(b"\nLEAN_EXPORT ",start)
            symbols[symbol]=code[start:end]
        assert b" = l_Patchelf_Elf_ClassView_PathIndex_chooseImpl(" in symbols["prepare"]
        units.append(symbols)
        print(patch or "original",len(f.read_bytes().splitlines()),len(code),wanted)
    assert units[0]==units[1]==units[2]
