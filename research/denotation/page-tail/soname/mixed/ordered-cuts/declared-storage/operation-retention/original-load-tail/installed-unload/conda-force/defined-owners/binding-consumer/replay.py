"""Check versioned AArch64 relocation slots independently of function invocation."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for arg in ("helper", "fixtures", "lean", "prefix"):
    p.add_argument(arg, type=lambda x: Path(x).resolve())
p.add_argument("--candidate-prefix",type=lambda x: Path(x).resolve())
a = p.parse_args()
image = runpy.run_path(str(a.helper / "inspect.py"))["Image"]
assert os.uname().machine == "aarch64"
def run(cmd, **kwargs):
    return subprocess.check_output(cmd, text=True, **kwargs)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix="symbol-consumer-") as tmp:
    d=Path(tmp)
    for name in ("12-original","12-upstream","12-stale","12.sites","36-original","36-upstream"):
        shutil.copyfile(a.fixtures/name,d/name)
    assert digest(d/"12-upstream")=="ad91e821a68d7396663eee79b59fddbd3b811819a866c0216234e9e037700615"
    elf=image(d/"12-upstream")
    text=elf.names.index(".text")
    comment=elf.names.index(".comment")
    data=bytearray(elf.data)
    struct.pack_into("<I",data,elf.read("Q",40)[0]+comment*elf.read("H",58)[0],elf.sh[text][0])
    (d/"duplicate").write_bytes(data)
    data=bytearray(elf.data)
    for sh in elf.sh:
        if sh[1] not in (2,11): continue
        for pos in range(sh[4],sh[4]+sh[5],sh[9]):
            _,info,_,idx,va,n=elf.read("IBBHQQ",pos)
            if idx==text and n and info%16 in (1,2,10):
                assert va+n<=0x3b74 or va>=0x3b78
    assert data[0x3b74:0x3b78]==bytes.fromhex("1f2003d5")
    data[0x3b74:0x3b78]=bytes.fromhex("ff031faa")
    (d/"nop").write_bytes(data)
    sym=elf.symbol(179)[1]
    assert sym[3:]==(10,0x7640,44) and elf.string(elf.offset(elf.dt[5])+sym[0])=="__fixunssfti"
    assert any(off==0x2fea0 and kind==1026 and idx==179 for _,off,kind,idx,_ in elf.uses)
    data=bytearray(elf.data)
    off=elf.offset(sym[4])
    data[off:off+12]=struct.pack("<III",0xd28000e0,0xd2800001,0xd65f03c0)
    (d/"seven").write_bytes(data)
    for x,expect in (("duplicate","f2c0e5d5f43b7f38a38307fcfbe45b34990016d233eea5ef8ed9cb26d10f78a9"),
                     ("nop","e0878677362350261d404253a27264878ccb5661451a8795714393bfe3d08104"),
                     ("seven","e901cf64b132d97797786cb4ad95da7f9862a25dbd731084cbcf672bbe9b8429")):
        assert digest(d/x)==expect
    for source in (a.helper/"slots.c",here/"invoke.c"):
        run(["cc","-O2",source,"-ldl","-o",d/source.stem])
    expected=run([d/"slots",d/"12-original",d/"12.sites"])
    assert len(expected.splitlines())==30
    env=dict(os.environ,LEAN_PATH=str(a.prefix))
    def probe(driver,*args):
        return run([a.lean,"-DwarningAsError=true","--run",here/driver,*args],cwd=d,env=env)
    for name in ("12-upstream","12-stale","duplicate","nop","seven"):
        assert run([d/"slots",d/name,d/"12.sites"])==expected
        assert run([d/"invoke",d/name]).strip()==("0 7" if name=="seven" else "0 42")
    obs=probe("CheckOwners.lean","12-upstream","duplicate","nop","seven")
    assert obs.count("Except.ok (Except.ok (), Except.ok ())")==3
    print(obs,end="")
    for prefix,count in (("12",4),("36",39)):
        obj=probe("Objs.lean",prefix+"-original",prefix+"-upstream").strip()
        assert obj==f"Except.ok ({count}, {count}, false, false, true, true)"
        print(prefix,obj)
    print("30 eager slots identical, __fixunssfti(42.0f) = 42 / 7")
    if a.candidate_prefix:
        proposals=["12-upstream","12-stale","nop","duplicate","seven"]
        cmd=[a.lean,"-DwarningAsError=true","--run",here/"Candidate.lean","12-original",*proposals]
        actual=run(cmd,cwd=d,env=dict(os.environ,LEAN_PATH=str(a.candidate_prefix)))
        expected=[f"{n}: Except.ok ()" if n!="12-stale" else
                  '12-stale: Except.error "retained relocated import binding changed"' for n in proposals]
        assert actual.splitlines()==expected
        print(actual,end="")
