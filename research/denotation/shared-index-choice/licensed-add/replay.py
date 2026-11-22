"""Authenticate the warmed product or publication proof, regenerate sources, and replay ordinary ADD."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent/"reached/replay.py"))
sha = PARENT["sha"]


def extra(work, inputs):
    geometry = [(672,0,1,False,"at672"),(672,0,1,True,"at672hidden"),
                (976,1,1,False,"highbyte"),(976,2,1,False,"equalneighbor"),(976,0,2,False,"bothbytes")]
    for entry, delta, size, hide, label in geometry:
        b = bytearray(inputs[f"path-True-{hide}"].read_bytes())
        struct.pack_into("<Q", b, 24, entry)
        sections = PARENT["FIX"]["sections"](b)
        for symtab in [".dynsym",".symtab"]:
            tab = sections[symtab][2]
            names = next(h[4] for i,_,h in sections.values() if i == tab[6])
            for off in range(tab[4],tab[4]+tab[5],tab[9]):
                n = names + struct.unpack_from("<I",b,off)[0]
                if b[n:b.index(0,n)] == b"watch":
                    value, = struct.unpack_from("<Q",b,off+8)
                    struct.pack_into("<QQ",b,off+8,value+delta,size)
                    break
            else:
                raise AssertionError(symtab)
        inputs[label] = work / label
        inputs[label].write_bytes(b)


def replay(product, sdk, public):
    graph = json.load(gzip.open(HERE/"bindings.json.gz"))["graph"]
    for key,row in graph.items():
        prefix = product if key.startswith(("Patchelf.","Cli.")) else public
        if not prefix:
            continue
        f = prefix.joinpath(*key.split("."))
        for suffix,h in {".lean":row["source"],**row["facets"]}.items():
            assert sha(f.with_suffix(suffix).read_bytes()) == h,(key,suffix)
    with tempfile.TemporaryDirectory(prefix="index-license-") as name:
        w = Path(name)
        env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":os.pathsep.join(
            str(x) for x in [w,public,product] if x)}
        def lean(*args):
            return subprocess.run([sdk/"lean",*map(str,args)],cwd=w,env=env,text=True,capture_output=True)
        def checked(cmd):
            assert cmd.returncode == 0,(cmd.stdout,cmd.stderr)
            return cmd.stdout
        for leaf in ["Selected","Acquire","Historic","Containment"]:
            (w/(leaf+".lean")).write_bytes((HERE/(leaf+".lean")).read_bytes())
            checked(lean("-DwarningAsError=true","-o",leaf+".olean",leaf+".lean"))
        for leaf in ["Acquire","Containment",*(["FileResult"] if public else [])]:
            subprocess.run([sdk/"leanchecker","--fresh",leaf],cwd=w,env=env,check=True)
        inputs = {f"{kind}-{bool(entry)}-{hide}":src for kind,entry,hide,src in PARENT["sources"](w)}
        extra(w,inputs)
        (w/"Main.lean").write_text("import Patchelf.Main\n")
        first = json.loads((HERE/"cases.json").read_text())
        second = json.loads((HERE/"extra.json").read_text())
        for key,src in [*inputs.items(),("absent",inputs["path-True-False"])]:
            before = src.read_bytes()
            expected = first["absent"][1] if key == "absent" else (second|first)[key]["new"]
            dest = w/"edited.so"
            dest.write_bytes(b"sentinel")
            ret = lean("--run","Main.lean","--add-rpath","missing" if key=="absent" else "x","--output",dest,src)
            data = dest.read_bytes()
            actual = [ret.returncode,ret.stderr.strip(),sha(data),
                      None if ret.returncode else PARENT["guest"](dest),len(data)]
            assert src.read_bytes() == before and not ret.stdout and actual == expected,(key,actual,expected)
        paths = [inputs[k] for k in ["path-True-False","equalneighbor","bothbytes"]]
        assert checked(lean("-DwarningAsError=true","--run",HERE/"SourceCase.lean",*paths)) == (HERE/"expected-source.txt").read_text()
        if public:
            shape = checked(lean("-DwarningAsError=true","--run",HERE/"CertifiedCaller.lean",inputs["path-True-False"],inputs["path-True-True"],inputs["equalneighbor"]))
            assert shape.splitlines() == ["changed retained object byte","nonempty declared object data","nonempty declared object data"],shape
    print("Verified ordinary ADD, pre-write scalar choice and the independent retained watch.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("product",type=Path)
    ap.add_argument("--public",type=Path)
    ap.add_argument("--sdk",default=PARENT["SDK"],type=Path)
    args = ap.parse_args()
    replay(args.product.resolve(),args.sdk.resolve(),args.public.resolve() if args.public else None)
