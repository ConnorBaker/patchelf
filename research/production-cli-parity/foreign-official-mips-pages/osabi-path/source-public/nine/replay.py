"""Rebuild the grouped header/name proof on a source- and artifact-bound 391 product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import posixpath
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser()
p.add_argument("--sdk-bin", type=Path, required=True)
p.add_argument("--product", type=Path, required=True, help="391's lean directory containing source and compiler facets")
p.add_argument("--tmp-parent", type=Path, default=Path("/dev/shm"))
args = p.parse_args()
here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
sdk = args.sdk_bin.resolve()
product = args.product.resolve()
assert "f72c35b3f637c8c6571d353742168ab66cc22c00" in subprocess.check_output([sdk/"lean", "--version"], text=True)
m = json.loads(gzip.decompress((here/"manifest.json.gz").read_bytes()))
nodes, providers = m["nodes"], m["providers"]
def git(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", rev+":"+posixpath.normpath(path)])
def sha(b):
    return hashlib.sha256(b).hexdigest()
base = "research/production-cli-parity/foreign-official-mips-pages/"
mode = base+"same-spelling-mode/"
nom = mode+"normal-public/"
vp = mode+"virtual-readback/version-guards/"
rp = mode+"virtual-readback/retained-roles/"
rev = "38f532438ccdf52009fee3ab7a90dfb57005fb0d"
oldrefs = {"NarrowStored":base+"residual-consumers/backing-insertion/source-geometry/field-image/public-realization/selected-meaning/stored-reader/NarrowStored.lean",
           **{n:"research/production-cli-parity/foreign-soname/fresh-allocation-closure/reader-sharing/joined-5df/generic-role-projection/joined-9796/original-path/source/"+n+".lean" for n in ["Trace","Origin"]}}
with tempfile.TemporaryDirectory(prefix="grouped-nine-", dir=args.tmp_parent) as td:
    tmp = Path(td)
    src, lib, vs = [tmp/n for n in ["src", "lib", "versions"]]
    for folder in [src, lib, vs]: folder.mkdir()
    env = dict(os.environ, LEAN_PATH=str(lib)+":"+str(product), PATH=str(sdk)+":"+os.environ["PATH"])
    # Resolve the historical decoded-version proof sources using their original Git ledger.
    refs = json.loads(gzip.decompress(git(rev, vp+"sources.json.gz")))
    for n,r in refs.items():
        if "commit" in r: b = git(r["commit"],r["path"])
        elif "gzip" in r: b = gzip.decompress(git(rev,vp+r["gzip"]))
        else: b = git(rev,vp+r["file"])
        (vs/(n+".lean")).write_bytes(b)
    def patch(path, data):
        subprocess.run(["patch","-s","-p1"],cwd=path,input=data,check=True)
    patch(vs,gzip.decompress(git(rev,vp+"derived.patch.gz")))
    for n,delta in json.loads(git(rev,vp+"resolved/overrides.json"))["resolved"].items():
        (vs/(n+".lean")).write_bytes(git(rev,vp+"resolved/source/"+n+".lean"))
        if delta: patch(vs,gzip.decompress(git(rev,vp+"resolved/"+delta)))
    roles = json.loads(git(rev,rp+"source-refs.json"))
    normal = "99ffef45af451189965150661246025195cf3925"
    tracked = set(subprocess.check_output(["git","-C",repo,"ls-tree","-r","--name-only",normal,"--",nom+"source"],text=True).splitlines())
    for n,provider in providers.items():
        rel = Path(*n.split(".")).with_suffix(".lean")
        if provider == "391":
            assert sha((product/rel).read_bytes()) == nodes[n]["source"], n
            assert sha((product/rel.with_suffix(".olean")).read_bytes()) == nodes[n]["olean"], n
            continue
        if provider == "here": b = (here/"source"/rel).read_bytes()
        elif isinstance(provider,list): b = git(*provider)
        elif nom+"source/"+str(rel) in tracked: b = git(normal,nom+"source/"+str(rel))
        elif n in oldrefs: b = git("a59fbd9ce2b44d4e7eab2f8eb22f681a32559151",oldrefs[n])
        elif (vs/rel).exists(): b = (vs/rel).read_bytes()
        else:
            r = roles[n]
            b = git(r.get("commit",rev),r["path"] if "commit" in r else rp+r["path"])
        (src/rel).write_bytes(b)
    patch(src,(here/"generalize.patch").read_bytes())
    done=set()
    for n in providers:
        if providers[n] != "391": assert sha((src/(n+".lean")).read_bytes())==nodes[n]["source"],n
    def build(n):
        if n in done: return
        for parent in nodes[n]["imports"]: build(parent)
        if providers[n] != "391":
            source=src/(n+".lean")
            subprocess.run([sdk/"lean","--root",src,"-DwarningAsError=true","-o",lib/(n+".olean"),source],env=env,check=True)
            outs=subprocess.check_output([sdk/"lean","--deps",source],env=env,text=True).splitlines()
            actual={path.relative_to(root).with_suffix("").as_posix().replace("/",".") for path in map(Path,outs)
                    for root in [lib,product] if path.is_relative_to(root)}
            assert actual==set(nodes[n]["imports"]),(n,actual,nodes[n]["imports"])
        done.add(n)
    for n in ["GroupCases","GroupObserved","PureMode"]:
        build(n)
        subprocess.run([sdk/"leanchecker",n],env=env,check=True)
    assert len(done)==len(nodes)
    module = git("8d7683ef",mode+"replay.py").decode().split("def main(t):")[0]
    prepare = {}
    exec(module,prepare)
    b = bytearray(gzip.decompress(git("471decca",base+"version-filename-origin/source.gz")))
    b[772:780] = bytes.fromhex("01000000cd000000")
    split = prepare["prepare"](b,"split-order")
    fixture = {}
    exec(git("902e35478",base+"osabi-path/retained/fixtures.py").decode().split('if __name__')[0],fixture)
    inputs = {"split":split,**{"at"+str(i):fixture["make"](split,i) for i in (7,8)}}
    for suffix,val in [("valid",1),("invalid",0xffffff)]:
        data=bytearray(split)
        for off in [684,71568]:
            assert struct.unpack_from("<II",data,off)==(0x70000001,1)
            struct.pack_into("<II",data,off,0x6ffffefc,val)
        inputs["audit-"+suffix]=data
    driver = "import GroupCases\n"
    for n,b in inputs.items():
        (tmp/n).write_bytes(b)
        driver += "#eval runGroup "+json.dumps(str(tmp/n))+"\n"
    trial=tmp/"Cases.lean"
    trial.write_text(driver)
    result=subprocess.check_output([sdk/"lean","-DwarningAsError=true",trial],env=env,text=True)
    assert result==(here/"cases.log").read_text(),result
    print(f"{len(nodes)} inputs bound; both theorem kernels checked; 30 case outcomes match")
