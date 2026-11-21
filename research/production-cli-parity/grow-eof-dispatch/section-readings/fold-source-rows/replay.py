"""Replay the affected source reverse from the selected 42bf proof compiler inputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = "0e78e045c4c2b020fc8fca762fe9b515a6bd7a93"
ENTRY = "Patchelf.Elf.LayoutEngine"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repository", type=Path)
parser.add_argument("parent_main", type=Path, help="authenticated 144-module direct compiler tier")
parser.add_argument("sdk", type=Path, help="matched Lean 4.29.1 SDK")
opt = parser.parse_args()
repo, donor, sdk = (p.resolve() for p in (opt.repository, opt.parent_main, opt.sdk))
old, new = [json.loads(gzip.decompress((HERE / name).read_bytes())) for name in
            ["parent.json.gz", "bindings.json.gz"]]
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def fetch(key):
    return subprocess.check_output(["git", "show", PARENT + ":" + key], cwd=repo)
def closure(roots, direction):
    result = set(roots)
    while True:
        extra = direction(result) - result
        if not extra:
            return result
        result |= extra
main = closure(["Patchelf.Main"], lambda ms: {x for m in ms for x in old[m]["deps"]})
reverse = closure([ENTRY], lambda ms: {m for m,r in old.items() if ms & r["deps"].keys()})
assert len(main)==144 and len(reverse)==34
def link_by_value(src, dst):
    try:
        os.link(src.resolve(), dst)
    except OSError:
        shutil.copyfile(src, dst)
with tempfile.TemporaryDirectory(prefix="original-section-fold-") as temporary:
    tmp = Path(temporary)
    (tmp / "version").write_bytes(fetch("version"))
    cs = {}
    def cmd(prefix, args):
        return subprocess.check_output([str(x) for x in args], cwd=prefix, env={
          **os.environ, "PATH": str(sdk/"bin")+":"+os.environ["PATH"],
          "LEAN_PATH": str(prefix), "LEAN_NUM_THREADS":"2"})
    def path(prefix,m,e):
        return prefix/(m.replace(".","/")+e)
    def options(m):
        if m != ENTRY:
            return []
        setup=tmp/"module.setup.json"
        setup.write_text(json.dumps(dict(name=m,package="patchelf",isModule=True,
                                 importArts={},dynlibs=[],plugins=[],options={})))
        return ["--setup="+str(setup)]
    for label, manifest in [("parent",old),("candidate",new)]:
        prefix=tmp/label
        for m,row in manifest.items():
            f=path(prefix,m,".lean");f.parent.mkdir(parents=True,exist_ok=True)
            inherited=(m in main) if label=="parent" else (m not in reverse)
            if inherited:
                src=donor if label=="parent" else tmp/"parent"
                for e,h in row["facets"].items():
                    p=path(src,m,e);assert digest(p)==h,(m,e)
                    link_by_value(p,path(prefix,m,e))
            else:
                f.write_bytes(fetch("lean/"+m.replace(".","/")+".lean"))
        if label=="candidate":
            cmd(prefix,["patch","-s","-p2","-i",HERE/"product.patch"])
        todo=(set(manifest)-main) if label=="parent" else set(reverse)
        def build(m):
            rel=m.replace(".","/")
            c=tmp/(label+"-"+m+".c")
            cmd(prefix,[sdk/"bin/lean","-s","131072","-DwarningAsError=true",*options(m),
                        "-c",c,"-o",rel+".olean",rel+".lean"])
            cs[label,m]=digest(c)
        with ThreadPoolExecutor(3) as pool:
            while todo:
                ready={m for m in todo if not (todo & manifest[m]["deps"].keys())}
                assert ready
                list(pool.map(build, sorted(ready)));todo-=ready
        for m,row in manifest.items():
            for e,h in row["facets"].items():
                assert digest(path(prefix,m,e))==h,(label,m,e)
            deps=cmd(prefix,[sdk/"bin/lean","--deps",m.replace(".","/")+".lean"]).decode().splitlines()
            actual={Path(f).relative_to(prefix).as_posix().removesuffix(".olean").replace("/","."):digest(Path(f))
                    for f in deps if Path(f).is_relative_to(prefix)}
            assert actual==row["deps"],(label,m)
        shutil.copyfile(HERE/"API.lean",prefix/"API.lean")
        out=cmd(prefix,[sdk/"bin/lean","-DwarningAsError=true","API.lean"])
        assert sorted(out.splitlines())==gzip.decompress((HERE/"public-types.jsonl.gz").read_bytes()).splitlines()
        shutil.copyfile(HERE/"Controls.lean",prefix/"Controls.lean")
        cmd(prefix,[sdk/"bin/lean","-DwarningAsError=true","-o","Controls.olean","Controls.lean"])
        cmd(prefix,[sdk/"bin/leanchecker","-v","Controls","Patchelf.Elf.LayoutEngine","Patchelf.Elf.GrowEOF",
                    "Patchelf.Elf.Encoder","Patchelf.Elf.OpAdapterPreservation","Patchelf.Main","Patchelf"])
    for m in sorted(reverse):
        if ("parent",m) not in cs:
            c=tmp/("parent-"+m+".c")
            cmd(tmp/"parent",[sdk/"bin/lean","-s","131072","-DwarningAsError=true",*options(m),
                             "-c",c,m.replace(".","/")+".lean"])
            cs["parent",m]=digest(c)
        assert cs["parent",m]==cs["candidate",m],m
    print("157 modules, 418 direct edges, 34 reverse clients, 170 public declarations, paired C and kernels passed")
