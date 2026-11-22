"""Compare two real ELF interpreters with identical headers and opposite path policies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "selected": "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981",
    "e3ba": "0643891ecb5debd27a623f38e3878f3bc18a6464dc101f43df263fa10bea692a",
    "candidate": "b1b24e89d20fc2a3c58fb9c2e5e7c324007b43d9907cfbe90e30b7716a21fcc1",
    "upstream": "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(stage, editors):
    assert os.uname().machine == "aarch64"
    assert all(sha(editor) == EXPECTED[key] for key,editor in editors.items())
    ldso = stage/"ld-linux-aarch64.so.1"
    guest = stage/"guest"
    (stage/"guest.S").write_text(
        '.section .interp,"a"\n.asciz "'+str(ldso)+'"\n.text\n.global _start\n'
        '_start:\n mov x0,#43\n mov x8,#93\n svc #0\n')
    (stage/"symbols.map").write_text("GLIBC_PRIVATE { global: probe; local: *; };\n")
    def cmd(*args):
        return subprocess.check_output(args,cwd=stage)
    cmd("as","-o","guest.o","guest.S")
    cmd("ld","-o","guest","guest.o")
    assert str(ldso).encode() in cmd("readelf","-lW",guest)
    for strict in [0,1]:
        cmd("cc","-fPIC","-c",f"-DSTRICT={strict}",HERE/"forward-interp.S","-o","boot.o")
        cmd("cc","-nostdlib","-shared","-Wl,--build-id=none,-e,_start,-soname,ld-linux-aarch64.so.1,--version-script=symbols.map",
            "-o",f"policy{strict}","boot.o")
    originals = [stage/"policy0",stage/"policy1"]
    a,b = (p.read_bytes() for p in originals)
    differences = [i for i,(x,y) in enumerate(zip(a,b)) if x!=y]
    assert len(a)==len(b) and len(differences)==1
    assert a[differences[0]] ^ b[differences[0]] == 0x20
    records = {}
    for strict,source in enumerate(originals):
        assert b"GLIBC_PRIVATE" in cmd("readelf","-VW",source)
        assert b"INTERP" not in cmd("readelf","-lW",source)
        rows={}
        for key in ["original",*editors]:
            for tag in (["none"] if key=="original" else ["RPATH","RUNPATH"]):
                if key=="original":
                    shutil.copyfile(source,ldso)
                else:
                    ldso.write_bytes(b"untouched destination")
                    cmd(editors[key],*(["--force-rpath"] if tag=="RPATH" else []),
                        "--set-rpath","$ORIGIN/../lib","--output",ldso,source)
                ldso.chmod(0o755)
                dyn=cmd("readelf","-dW",ldso)
                assert b"[ld-linux-aarch64.so.1]" in dyn
                if tag!="none":
                    assert ("("+tag+")").encode() in dyn and b"[$ORIGIN/../lib]" in dyn
                else:
                    assert b"RPATH" not in dyn and b"RUNPATH" not in dyn
                result=subprocess.run([guest],cwd=stage).returncode
                assert result==(127 if strict and tag!="none" else 43)
                assert cmd(sys.executable,"-c","import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).probe())",ldso)==b"47\n"
                rows[key+"/"+tag]={"sha256":sha(ldso),"guest":result,"dlopen":47}
        records[strict]=rows
    return {"inputDifferenceAtFileOffset":differences[0],"policies":records}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in EXPECTED:
        parser.add_argument(key,type=lambda s:Path(s).resolve())
    with tempfile.TemporaryDirectory(prefix="real-elf-interpreters-") as tmp:
        print(json.dumps(run(Path(tmp),vars(parser.parse_args())),indent=2))
