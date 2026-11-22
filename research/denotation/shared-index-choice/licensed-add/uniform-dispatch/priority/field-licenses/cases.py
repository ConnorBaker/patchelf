"""Apply ordinary bare ADD to actual GNU/AArch64 and installed Nix originals."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent.parent
observer = runpy.run_path(str(here / "address-observer.py"))
registered = json.loads((here / "address-observer.json").read_bytes())
nix = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def widen(data):
    s = observer["sections"](data)
    index = s[".bss"][0]
    at = struct.unpack_from("<Q", data, 40)[0] + 64 * index
    image = bytearray(data)
    struct.pack_into("<Q", image, at + 32, 2)
    tab = s[".symtab"][2]
    symbol, = [i for i in range(tab[4], tab[4]+tab[5], tab[9])
               if struct.unpack_from("<HQQ", data, i+6) == (index, 128, 1) and data[i+4] & 15 == 1]
    struct.pack_into("<Q", image, symbol + 16, 2)
    return image


def main():
    a = argparse.ArgumentParser(description=__doc__)
    for name in ("sdk", "product", "source", "provider"):
        a.add_argument(name, type=lambda x: Path(x).resolve())
    q = a.parse_args()
    src = q.source.read_bytes()
    assert sha(src) == registered["offset"]["source"]["sha256"]
    assert sha(q.provider.read_bytes()) == "9188f379f8b6fefb4303b595a671dd50db933b158b6f1a97026453a3d08a18eb"
    env = dict(os.environ, LEAN_PATH=str(q.product), PATH=f"{q.sdk}:{os.environ['PATH']}")
    rows = {}
    with tempfile.TemporaryDirectory(prefix="elf-licensed-load-") as tmp:
        w = Path(tmp)
        (w / "Run.lean").write_text("import Patchelf.Main\n")
        shutil.copyfile(q.provider, w / "libpkgdep.so")

        def ordinary(key, data, arg, expect, addr=None):
            inp, out = w / f"{key}.src", w / f"{key}.so"
            inp.write_bytes(data)
            out.write_bytes(b"sentinel")
            before = out.stat()
            proc = subprocess.run([q.sdk/"lean","--run",w/"Run.lean","--add-rpath",arg,"--output",out,inp],
                                  cwd=w,env=env,text=True,capture_output=True)
            row = dict(source=sha(data), status=proc.returncode, stderr=proc.stderr.strip(), stdout=proc.stdout.strip())
            emitted = out.read_bytes()
            assert proc.returncode == expect and not proc.stdout, row
            if expect:
                row["preserved"] = emitted == b"sentinel" and (before.st_mtime_ns,before.st_mode) == (out.stat().st_mtime_ns,out.stat().st_mode)
                assert row["preserved"] and row["stderr"] == "patchelf: ADD placements disagree with original package observations", row
            else:
                assert not proc.stderr, row
                row["output"] = sha(emitted)
                if addr is not None:
                    row["load_offset"] = struct.unpack_from("<Q", emitted, 128)[0]
                    for field,path in [("old_live",inp),("new_live",out)]:
                        val=subprocess.check_output([sys.executable,"-IS",here/"live.py",path,str(addr)],text=True)
                        row[field]=list(map(int,val.split()))
                    assert row["new_live"][:4] == [37,100,356,row["old_live"][3]], row
                reads = subprocess.check_output([q.sdk/"lean","--run",here/"normal-native-6ea77debd/Roots.lean",
                                                 f"{inp.name}={out.name}"],cwd=w,env=env,text=True)
                row["readback"] = reads.strip()
                assert "false" not in reads and reads.count("[true, true, true]") == 10, row
            rows[key]=row
            return emitted

        for idx,(key,addr) in enumerate([("offset",128),("virtual_address",136),("physical_address",144),
                                          ("file_size",152),("memory_size",160)]):
            data = observer["move_observer"](src,addr)
            ordinary(key,data,"x",0,addr)
            if idx < 3:
                assert rows[key]["output"] == registered[key]["feasible"]["sha256"]
            assert rows[key]["load_offset"] == 0xfbc0
        zero=observer["move_observer"](src,144)
        struct.pack_into("<Q",zero,144,0)
        ordinary("zero_physical_address",zero,"x",0,144)
        assert rows["zero_physical_address"]["load_offset"] == 0xfc78
        ordinary("two_offset_bytes",widen(src),"x",1)
        first=ordinary("nix_first",nix.read_bytes(),"$ORIGIN/../lib",0)
        second=ordinary("nix_repeat",first,"$ORIGIN/plugins",0)
        assert sha(first) == "b280fccf2514d42d90371d6f07fd6ed7d6d7221437e1b5b687b40b5a0406d241"
        assert sha(second) == "a74e2f35a91e98b86f74a127cd10a637dfb5e74073ed7ab03de0addbb64f389f"
    print(json.dumps(rows,indent=2))


if __name__ == "__main__":
    main()
