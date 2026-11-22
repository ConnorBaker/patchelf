"""Rebuild the changed VM and original-only bit/wire proof over a matched 15113183 donor."""
import argparse
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STOCK = "15113183d0e1407909d782276815249138fb1c73"
def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def sha(data):
    return hashlib.sha256(data).hexdigest()
def link(src, dest):
    try:
        os.link(src.resolve(), dest)
    except OSError:
        shutil.copyfile(src, dest)
def fixtures(w):
    runpy.run_path(str(HERE.parent / "inputs.py"))["make"](w)
    src = (w/"watched").read_bytes()
    for label, index in [("separate",16),("shared",31)]:
        b = bytearray(src)
        b[328:340] = b"riginal/long"
        struct.pack_into("<Q", b, 416, index)
        (w/label).write_bytes(b)
    b = bytearray(src)
    pos = 0x2d0 + 6*64 + 24
    struct.pack_into("<Q", b, pos, struct.unpack_from("<Q",b,pos)[0]-1)
    (w/"overlap-src").write_bytes(b)
    for label, address in [("opaque-slot",341),("opaque-neighbor",340)]:
        b = bytearray(src)
        ph = 1456
        b[ph:ph+112] = b[64:176]
        struct.pack_into("<Q",b,32,ph)
        struct.pack_into("<H",b,56,3)
        struct.pack_into("<QQ",b,ph+32,2049,2049)
        struct.pack_into("<IIQQQQQQ",b,ph+112,0x6f27e335,4,address,0x400000+address,
                         0x400000+address,1,1,1)
        (w/label).write_bytes(b)

def replay(w, repo, sdk, base):
    expected = read(HERE/"bindings.json.gz")
    old = read(HERE/"parent-vm.json.gz")["facets"]
    earlier = read(HERE/"validator-source.json.gz")
    raw = w/"src"
    lib = w/"lib"
    raw.mkdir()
    lib.mkdir()
    env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(lib)}
    def run(args, cwd=raw, check=True):
        p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True)
        if check and p.returncode:
            raise RuntimeError(p.stdout+p.stderr)
        return p
    shutil.copyfile(base/"version",w/"version")
    for n in old:
        rel = Path(*n.split("."))
        path = raw/rel.with_suffix(".lean")
        path.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(base/"src"/rel.with_suffix(".lean"),path)
    run(["patch","-p2","-i",HERE/"product.patch"])
    changed = {"Patchelf.CLI.Flags","Patchelf.Elf.MappedPathSet"}
    for n in TopologicalSorter({n:r["direct"] for n,r in expected.items()}).static_order():
        row = expected[n]
        rel = Path(*n.split("."))
        p = raw/rel.with_suffix(".lean")
        if n not in old:
            p.parent.mkdir(parents=True,exist_ok=True)
            if n.startswith("Patchelf."):
                p.write_bytes(subprocess.check_output(["git","-C",repo,"show",f"{STOCK}:lean/{rel}.lean"]))
            elif n in earlier:
                p.write_text(earlier[n])
            else:
                shutil.copyfile(HERE/p.name,p)
        assert sha(p.read_bytes()) == row["source"], n
        o = lib/rel.with_suffix(".olean")
        o.parent.mkdir(parents=True,exist_ok=True)
        if n not in old or n in changed or changed.intersection(row["direct"]):
            changed.add(n)
            run([sdk/"lean","-DwarningAsError=true","-o",o,p.relative_to(raw)])
        else:
            assert row["facets"] == old[n], n
            for ext in row["facets"]:
                link(base/"lib"/rel.with_suffix(ext),lib/rel.with_suffix(ext))
        for ext,h in row["facets"].items():
            assert sha((lib/rel.with_suffix(ext)).read_bytes()) == h,(n,ext)
        deps = { ".".join(Path(line).relative_to(lib).with_suffix("").parts)
                for line in run([sdk/"lean","--deps",p.relative_to(raw)]).stdout.splitlines()
                if Path(line).is_relative_to(lib) }
        assert deps == set(row["direct"]), n
    for n in ["Acquire","FitWire","AtCommand"]:
        run([sdk/"leanchecker",n],lib)
    cases = w/"cases"
    cases.mkdir()
    fixtures(cases)
    for name, digest in json.loads((HERE/"originals.json").read_text()).items():
        assert sha((cases/name).read_bytes()) == digest, name
    names = ["watched","first-src","soname-src","terminator-src","separate","shared","overlap-src","opaque-slot","opaque-neighbor"]
    for file,sub,log in [("CheckSource",names,"final-source.log"),
                         ("CheckWire",["watched","first-src","soname-src","overlap-src","opaque-neighbor"],"final-wire.log")]:
        p = run([sdk/"lean","--run",HERE/(file+".lean"),*sub],cases)
        assert p.stdout == (HERE/log).read_text(), file
    for r in json.loads((HERE/"matrix.json").read_bytes()):
        out = cases/"out"
        src = cases/r["src"]
        digest = sha(src.read_bytes())
        out.write_bytes(b"keep")
        flags = ["--force-rpath"] if r["force"] else []
        p = run([sdk/"lean","--run",HERE/"Trial.lean",r["hint"],r["obs"],str(src),*flags,
                 "--set-rpath",r["text"],"--output",out],cases,False)
        assert p.returncode == r["rc"] and p.stderr == r["stderr"],(r,p.stdout,p.stderr)
        assert sha(out.read_bytes()) == r["sha"] and sha(src.read_bytes()) == digest
        if not p.returncode:
            out.chmod(0o755)
            assert run([out],cases,False).returncode == r["exit"]
            roles = [t.strip() for t in run(["readelf","-dW",out],cases).stdout.splitlines()
                     if any(k in t for k in ["(SONAME)","(RPATH)","(RUNPATH)"])]
            assert roles == r["tags"]
    print(f"{len(expected)} source and facet bindings; three kernels; 54 source plans; ten wire cases; 36 ordinary commands.")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ["repo","sdk","base"]:p.add_argument(arg,type=Path)
    a=p.parse_args()
    with TemporaryDirectory(prefix="ordinary-fitted-replay-") as work:
        replay(Path(work),a.repo.resolve(),a.sdk.resolve(),a.base.resolve())
