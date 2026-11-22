"""Rebuild the occurrence proof against the package file-action product, then exercise the actual reader."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent / "replay.py"))
REPO = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
HISTORY = REPO / "research/production-cli-parity"
NAMES = ("NoteMemoryView", "ObjectRoster", "ObjectReadFrame")
CASES = [
    "Except.ok () linked=[200, 200] mapped=5x2",
    'Except.error "changed enrolled object bytes" linked=[200, 224] mapped=5x2',
    'Except.error "changed symbol table" linked=[200, 1] mapped=5x2',
    'Except.error "changed symbol table" linked=[200, 200] mapped=5x2',
]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sources(work):
    note = HISTORY / "foreign-stored-needed/dormant-cache/NoteMemoryView.lean"
    obj = HISTORY / "installed-nix-version-needs/growing-objects-source/source/ObjectSupport.lean"
    assert sha(note) == "6ea1ef0de73d3faec408e45a5dc1a16922b234cf08171fa637fdc9963fdcddc1"
    assert sha(obj) == "580412104399361cc7907d7c36921e923427495c3d8f83685baa1438b0dd9a72"
    work.mkdir(exist_ok=True)
    shutil.copyfile(note, work / note.name)
    subprocess.run(["patch","-s","-p0","-i",HERE / "NoteMemoryView.patch"], cwd=work, check=True)
    selected = obj.read_text().split("set_option maxHeartbeats 300000\n",1)[1].split("theorem structuredObject_eq",1)[0]
    (work / "ObjectRoster.lean").write_text("import Patchelf.Elf.ClassObjects\nopen Patchelf.Elf ClassView\nnamespace VersionSupport\n" + selected + "end VersionSupport\n")
    shutil.copyfile(HERE / "ObjectReadFrame.lean", work / "ObjectReadFrame.lean")

def verify(sdk, product, work, check_kernel=True):
    sources(work)
    env = dict(os.environ, LEAN_PATH=f"{work}:{product}", PATH=f"{sdk}:{os.environ['PATH']}")
    def cmd(*args):
        return subprocess.check_output([*args], cwd=work, env=env, text=True)
    ledger = json.loads(gzip.decompress((HERE.parent / "bindings.json.gz").read_bytes()))
    upper = {}
    cone = set()
    def visit(name):
        if name in cone:
            return
        cone.add(name)
        row = ledger[name]
        src = product / PARENT["module"](name)
        assert sha(src) == row["source"], name
        for ext, digest in row["facets"].items():
            assert sha(src.with_suffix(ext)) == digest, (name,ext)
        for child in row["imports"]:
            visit(child)
    for name in NAMES:
        src = work / (name + ".lean")
        deps = []
        for item in cmd(sdk/"lean", "--deps", src).splitlines():
            path = Path(item)
            for tier in [product,work]:
                if path.is_relative_to(tier):
                    mod = ".".join(path.relative_to(tier).with_suffix("").parts)
                    deps.append(mod)
                    if tier == product:
                        visit(mod)
        cmd(sdk/"lean", "-j1", "-DwarningAsError=true", "-o", src.with_suffix(".olean").name, src.name)
        upper[name] = {"source":sha(src),"olean":sha(src.with_suffix(".olean")),
                       "lines":len(src.read_bytes().splitlines()),"imports":sorted(deps)}
    audited = cmd(sdk/"lean", "-DwarningAsError=true", HERE/"Audit.lean").splitlines()
    report = {"upper": upper, "owned_standard_axiom_audit":audited,
              "product_imports":sorted(cone), "total_source_lines":sum(ledger[n]["lines"] for n in cone)+sum(r["lines"] for r in upper.values()),
              "product_ledger":sha(HERE.parent/"bindings.json.gz")}
    assert report == json.loads((HERE/"receipt.json").read_text()), report
    if check_kernel:
        cmd(sdk/"leanchecker", "--fresh", "ObjectReadFrame")
    from native import fixtures
    files = work/"inputs"
    files.mkdir()
    fixtures(REPO,files)
    assert sha(files/"watch")=="d7584c728bcda90aa99634d715b29c0744bae6904bc9e027ed19ab420fcf31f6"
    actual=cmd(sdk/"lean", "-DwarningAsError=true", "--run", HERE/"OccurrenceCase.lean", files/"watch").splitlines()
    assert actual == CASES, actual
    print("\n".join(actual))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk",type=Path)
    ap.add_argument("--product",type=Path,help="already authenticated package file-action product")
    args=ap.parse_args()
    sdk=args.sdk.resolve()
    with TemporaryDirectory(prefix="patchelf-occurrence-frame-") as temp:
        stage=Path(temp)
        product=args.product.resolve() if args.product else stage/"product"
        if not args.product:
            PARENT["sources"](product)
            assert PARENT["bindings"](sdk,product,True)==json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))
        verify(sdk,product,stage/"proof")
