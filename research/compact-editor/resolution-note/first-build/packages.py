"""First-build original note copy and mapped-reader controls on an ordinary GNU DSO."""
from pathlib import Path
import hashlib
import os
import runpy
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
directory = runpy.run_path(str(HERE.parent/"structure/replay.py"))["directory"]
DESC = b"libstable.so\0?$ORIGIN\0\0"

def guest(path):
    cmd = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).package_status())"
    assert subprocess.check_output([sys.executable, "-c", cmd, path.resolve()]) == b"17\n"

def check(native):
    env = os.environ.copy()
    env.pop("PATCHELF_DEBUG", None)
    Path("provider.c").write_text("int value(void){return 17;}\n")
    Path("package.c").write_text("extern int value(void); int package_status(void){return value();}\n")
    cc = ["cc","-fPIC","-shared","-nostdlib"]
    subprocess.run([*cc,"-Wl,--build-id=none,-soname,libstable.so","-o","libstable.so","provider.c"],check=True)
    raw = {}
    for name, opts in (("original","--build-id=sha1"), ("small","--build-id=none,--strip-all,--hash-style=sysv,-z,max-page-size=4096,-z,common-page-size=4096,-z,noseparate-code")):
        source = Path(name+".so")
        subprocess.run([*cc,"-Wl,"+opts+",-rpath,$ORIGIN","-o",source,"package.c","-L.","-lstable"],check=True)
        raw[name] = source.read_bytes()
    at, row = next((at,p) for at,p in directory(raw["original"])[1] if p[0] == 4 and p[7] <= 4)
    equal = bytearray(raw["original"])
    struct.pack_into("<Q",equal,at+8,len(equal))
    equal.extend(raw["original"][row[2]:row[2]+row[5]])
    raw["equal"] = bytes(equal)
    equal[-1] ^= 1
    raw["changed"] = bytes(equal)
    for name,b in raw.items():
        source, edited = Path(name+".so"), Path(name+".out")
        source.write_bytes(b)
        guest(source)
        probe = lambda f: subprocess.check_output(["lean","--run",HERE/"Probe.lean",f],text=True)
        original = probe(source)
        assert "cache absent true, fresh-pair false, relative true" in original
        assert ("false))" in original) == (name=="changed"), original
        edited.write_bytes(b"sentinel")
        explicit = subprocess.run([native,"--build-resolution-cache","--output",edited,source],env=env,capture_output=True)
        bare = subprocess.run([native,"--build-resolution-cache",source],env=env,capture_output=True)
        assert (bare.returncode,bare.stdout,bare.stderr) == (explicit.returncode,explicit.stdout,explicit.stderr)
        assert not bare.stdout
        if name=="changed":
            assert bare.returncode==1 and bare.stderr==b"patchelf: shadowed retained NOTE contents\n"
            assert edited.read_bytes()==b"sentinel" and source.read_bytes()==b
        else:
            assert bare.returncode==0 and not bare.stderr and source.read_bytes()==edited.read_bytes()!=b
            _,_,sections=directory(edited.read_bytes())
            _,_,sec=sections[b".note.nixos.ldcache"]
            payload=edited.read_bytes()[sec[4]:sec[4]+sec[5]]
            size=struct.unpack_from("<I",payload,4)[0]
            assert payload[20:20+size]==DESC and "fresh-pair true" in probe(edited)
            guest(source)
        print(name,len(b),hashlib.sha256(b).hexdigest(),bare.returncode,
              len(edited.read_bytes()),hashlib.sha256(edited.read_bytes()).hexdigest(),flush=True)

if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
