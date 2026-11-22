"""Check the stored-choice evidence with the selected 3785 native Lean prefix."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CHOICE = HERE.parents[1]
ORDINARY = CHOICE.parents[5]
REPO = next(p for p in HERE.parents if (p / "research/current-plan.json").is_file())
PRODUCT = CHOICE / "native-3785b44c4/main.json.gz"
TRAILER = REPO / "research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/original-command/read-sharing/two-modes/original-imports/indexed-projections/ordered-note/unversioned-import/plain-public/source/TrailerTransport.lean"
NAMES = ["SharedCheck","PublicationProjection","DataRoles","TrailerTransport","CleanupSource","StoredPolicy",
         "RestoreStored","StoredOriginal","GrowingLayout","SourceLayout","StoredFile","FirstCandidate"]
CASES = {"43": ("43","$ORIGIN/../lib"), "40": ("40","$ORIGIN/../lib"),
         "Fit": ("marked","$ORIGIN"), "Growth": ("marked","$ORIGIN/../lib")}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(up):
    public = ORDINARY / "publication"
    shutil.copyfile(public/"PublicationProjection.lean",up/"PublicationProjection.lean")
    roles = up/"DataRoles.lean"
    shutil.copyfile(public/"OrdinaryPublication.lean",roles)
    source = CHOICE/"from-original"
    subprocess.run(["patch","-s",roles,source/"PreparedRoles.patch"],check=True)
    patch = (source/"data/transport.patch").read_text().split("--- SourceData.lean\n",1)[0]
    subprocess.run(["patch","-s",roles],input=patch,text=True,check=True)
    shutil.copyfile(TRAILER,up/"TrailerTransport.lean")
    shutil.copyfile(CHOICE/"stored-check-reuse/SharedCheck.lean",up/"SharedCheck.lean")
    old = (ORDINARY/"cleanup/CleanupSource.lean").read_text()
    assert old.count("Bool.and_false,Bool.not_false") == 1
    (up/"CleanupSource.lean").write_text(old.replace("Bool.and_false,Bool.not_false","Bool.and_false,Bool.false_or,Bool.not_false"))
    for p in HERE.glob("*.lean"):
        shutil.copyfile(p,up/p.name)


def replay(sdk, lo, original=None):
    expected = json.loads((HERE/"results.json").read_text())
    assert sha(PRODUCT) == expected["nativeLedger"]
    normal = json.loads(gzip.decompress(PRODUCT.read_bytes()))["modules"]
    needed = set()

    def need(n):
        if n in needed:
            return
        needed.add(n)
        for child in normal[n]["direct"]:
            need(child)

    need("Patchelf.CLI.Flags")
    for n in sorted(needed):
        stem = lo / n.replace(".","/")
        for ext,digest in {".lean":normal[n]["sourceSHA"],**normal[n]["facets"]}.items():
            assert sha(Path(str(stem)+ext))==digest,(n,ext)
    with tempfile.TemporaryDirectory(prefix="stored-restore-") as temp:
        up = Path(temp).resolve()
        env = os.environ | {"LEAN_PATH":f"{up}:{lo}","PATH":f"{sdk}:{os.environ['PATH']}"}
        def run(*args,cwd=up):
            return subprocess.check_output(args,cwd=cwd,env=env,text=True)
        def original_edges(n):
            rel = n.replace(".","/")+".lean"
            paths = [Path(x).resolve() for x in run(sdk/"lean","--deps",rel,cwd=lo).splitlines()]
            edges = sorted(x.relative_to(lo).with_suffix("").as_posix().replace("/",".")
                           for x in paths if x.is_relative_to(lo))
            assert sorted(set(edges))==sorted(normal[n]["direct"]),(n,edges)
        with ThreadPoolExecutor(max_workers=6) as workers:
            list(workers.map(original_edges,sorted(needed)))
        stage(up)
        for n in NAMES:
            assert sha(up/(n+".lean"))==expected["proofs"][n]["source"],n
            paths = [Path(x).resolve() for x in run(sdk/"lean","--deps",n+".lean").splitlines()]
            direct = sorted(p.relative_to(up if p.is_relative_to(up) else lo).with_suffix("").as_posix().replace("/",".")
                            for p in paths if p.is_relative_to(up) or p.is_relative_to(lo))
            assert direct==sorted(expected["proofs"][n]["direct"]),(n,direct)
            run(sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
            assert sha(up/(n+".olean"))==expected["proofs"][n]["olean"],n
        for n in ["FirstCandidate","StoredOriginal","StoredFile","GrowingLayout"]:
            run(sdk/"leanchecker",n)
        assert run(sdk/"lean","-DwarningAsError=true","Audit.lean").strip()==expected["audit"]
        if original:
            make=runpy.run_path(str(CHOICE.parent/"replay.py"))
            b=original.read_bytes()
            assert sha(original)==expected["installed"]
            for off in [43,40]:
                (up/str(off)).write_bytes(make["with_os"](make["zero_comment"](b),off,1))
            m=bytearray((up/"43").read_bytes())
            assert m[1048719]==0
            m[1048719]=165
            (up/"marked").write_bytes(m)
            for name,(file,raw) in CASES.items():
                case=expected["cases"][name]
                assert sha(up/file)==case["source"]
                lines=run(sdk/"lean","-DwarningAsError=true","--run","StoredCase.lean",file,name+"-out",raw)
                assert lines.strip()==case["observations"]
                assert sha(up/(name+"-out.normal"))==case["published"]
                if (up/(name+"-out")).exists():
                    assert sha(up/(name+"-out"))==case["prepared"]
                else:
                    assert case["prepared"] is None
            for file in ["43","40"]:
                assert run(sdk/"lean","-DwarningAsError=true","--run","GeometryCase.lean",file).strip()==expected["geometry"][file]
            holes = run(sdk/"lean","-DwarningAsError=true","--run","HoleCase.lean","marked","compare","$ORIGIN/../lib")
            assert holes.strip()==expected["restoration"]["observations"]
            assert sha(up/"compare.body")==expected["restoration"]["stored"]
            assert sha(up/"compare.preferred")==expected["restoration"]["restored"]
        print("verified",len(needed),"normal modules;",len(NAMES),"research modules;",expected["audit"])


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("sdk",type=Path)
    parser.add_argument("product",type=Path,help="flattened 3785 native sources and facets")
    parser.add_argument("--zstd",type=Path,help="registered original libzstd.so.1.5.7")
    a=parser.parse_args()
    replay(a.sdk.resolve(),a.product.resolve(),a.zstd.resolve() if a.zstd else None)
