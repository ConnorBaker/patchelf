"""Replay the pinned strip and scanner experiment, then exercise DEBUG on pristine Nix zlib."""
import ctypes
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory


def live(file):
    dso = ctypes.CDLL(file)
    library = ctypes.CDLL(None)
    link = ctypes.POINTER(ctypes.c_void_p)()
    library.dlinfo.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    assert library.dlinfo(dso._handle, 2, ctypes.byref(link)) == 0
    base, dynamic = link[0], link[2]
    for row in Path("/proc/self/maps").read_text().splitlines():
        fields = row.split()
        lo, hi = (int(s, 16) for s in fields[0].split("-"))
        if lo <= dynamic < hi:
            assert Path(fields[-1]).samefile(file)
            print(json.dumps({"dynamic_va":dynamic-base,"permissions":fields[1]}))
            return
    raise ValueError("missing active DYNAMIC mapping")


def dynamic(file):
    raw = file.read_bytes()
    h = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
    records = [struct.unpack_from("<II6Q",raw,h[4]+i*h[8]) for i in range(h[9])]
    p, = [r for r in records if r[0] == 2]
    rows = []
    for tag, value in struct.iter_unpack("<QQ",raw[p[2]:p[2]+p[5]]):
        if tag == 0:
            break
        rows.append((tag,value))
    return {"pos":p[2],"va":p[3],"size":p[5],"flags":p[1],
            "debug_values":[v for t,v in rows if t == 21]}


if sys.argv[1] == "--live":
    live(sys.argv[2])
    sys.exit()

prior, selected, upstream, scanner, receipt = (Path(s).resolve() for s in sys.argv[1:])
older = Path(__file__).resolve().parent.parent/"strip-70333467d"
driver = older/"nix.py"
client = older/"zlib_client.py"
def digest(b):
    return sha256(b).hexdigest()

assert digest(driver.read_bytes()) == "da8b285e0410c0c9d0dad8d3ea84d5f76c00d870a361514466d86301cc77c6ac"
assert digest(client.read_bytes()) == "fd4a2a10cc999a247a57113f98a4df994983fbfd1a52b02c915bbc69601a20d7"
# Retain the original experiment, updating only its three release executable pins.
source = driver.read_text()
old_pins = ["611caa82436cb774ef2fdab93abddf94b47285130448035c612f29ce9654665d",
            "2b4cf74384d035b066496ce7152c73070d53161aba7ce47286083f69e80722ca",
            "63a23f04e2b4f38f942dc16ef3b840ab9d4a06b82bd1d3fe13c3cb624e942c71"]
new_pins = [old_pins[1], "c6b73ae407e7af7e0b5e48e46ae085f846f1fb4bfb60b65a7a06cbd8a3ccf1b3",
            "b83e0c433d226b4b5f679aeb217aa102312ff6009ee11ea250b0d93b8907d00c"]
for before, after in reversed(list(zip(old_pins,new_pins))):
    assert source.count(before) == 1
    source = source.replace(before,after)
exec(compile(source,str(driver),"exec"), {"__file__":str(driver),"__name__":"__main__"})
data = json.loads(gzip.decompress(receipt.read_bytes()))
assert data["strip"]["candidate"] == data["strip"]["previous"]
assert all(g["candidate"] == g["previous"] for g in data["requesters"].values())

environment = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
environment["LC_ALL"] = "C"
def run(*args, check=True):
    return subprocess.run(args, env=environment, check=check, capture_output=True)

with TemporaryDirectory() as directory:
    work = Path(directory)
    original = work/"source.so"
    original.write_bytes((Path(data["store"])/"lib/libz.so.1").read_bytes())
    src = original.read_bytes()
    assert digest(src) == data["source_zlib"]
    first = dynamic(original)
    def observe(file):
        active = json.loads(run(sys.executable,__file__,"--live",file).stdout)
        result = run(sys.executable,"-S",client,file).stdout
        version, compressed = result.split(b"\n",1)
        assert digest(compressed) == data["strip"]["source_use"]["compressed_sha256"]
        assert active["dynamic_va"] == dynamic(file)["va"] and version == b"1.3.1"
        return active | {"version":version.decode(),"compressed_sha256":digest(compressed)}

    data["debug"] = {"source":first | observe(original), "commands":{}}
    for mode, argv in (("bare",[]),("keep",["--no-clobber-old-sections"])):
        trials = data["debug"]["commands"][mode] = {}
        for label,tool in (("previous",prior),("candidate",selected),("upstream",upstream)):
            out = work/"out.so"
            out.write_bytes(b"destination sentinel")
            result = run(tool,*argv,"--add-debug-tag","--output",out,original,check=False)
            trial = trials[label] = {"status":result.returncode,"stderr":result.stderr.decode(),
                                     "out_sha256":digest(out.read_bytes())}
            assert not result.stdout
            if result.returncode:
                assert mode == "keep" and label == "previous" and out.read_bytes() == b"destination sentinel"
                continue
            new = dynamic(out)
            retired = slice(first["pos"],first["pos"]+first["size"])
            trial.update(new, **observe(out), fixed_original_bytes=out.read_bytes()[retired] == src[retired])
            assert new["debug_values"] == [0]
            if mode == "keep":
                assert trial["fixed_original_bytes"]
    assert original.read_bytes() == src
receipt.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
