"""Replay the field comparison and source-qualified symbol owner result."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from variant import variant

HERE = Path(__file__).resolve().parent
PLACEMENT = Path("Patchelf/Elf/ClassPlacement.lean")
NAMES = ("ordinary", "forced", "empty", "unrepresentable", "already")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("sdk", "repo", "product"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--room", type=Path, help="existing compiled room prefix; otherwise rebuild seven small proof leaves")
    parser.add_argument("--study", action="store_true")
    args = parser.parse_args()
    sdk, repo, product = (x.resolve() for x in (args.sdk,args.repo,args.product))
    def git_blob(rev):
        return subprocess.check_output(["git","-C",repo,"show",rev])
    original = git_blob("d9e9a3d8:lean/" + str(PLACEMENT)).decode()
    assert original == (product / PLACEMENT).read_text()
    fixture = git_blob("2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386")
    assert digest(fixture) == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    def run(cwd, prefix, binary, *argv):
        env = dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"],
                   LEAN_PATH=os.pathsep.join(map(str, (cwd,*prefix))))
        subprocess.run([sdk/binary,*argv],cwd=cwd,env=env,check=True)
    def compile(cwd,prefix,mod):
        run(cwd,prefix,"lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean")
    with tempfile.TemporaryDirectory(prefix="i386-scalar-replay-") as root:
        p = Path(root)
        room = args.room.resolve() if args.room else p/"room"
        if not args.room:
            room.mkdir()
            source_packet = HERE.parent/"room-assignments"
            foreign = "research/production-cli-parity/foreign-official-mips-pages/"
            prior = "4c4ae8dee253e9ccf5c35f8582fdbe8826829605:"
            inherited = {
                "Room": "research/production-cli-parity/path-insertion/Room.lean",
                "ScalarRead": foreign+"osabi-path/nonmips/composed-i386/source-assessment/append-row/ScalarRead.lean",
                "RoomEffect": foreign+"residual-consumers/backing-insertion/source-geometry/RoomEffect.lean",
            }
            for m in ("Room","ScalarRead","RoomEffect","RoomSelection","AtEmit","RoomScalar","RoomWords"):
                dest = room/(m+".lean")
                if m in inherited:
                    dest.write_bytes(git_blob(prior+inherited[m]))
                else:
                    shutil.copyfile(source_packet/dest.name,dest)
                if m == "RoomEffect":
                    subprocess.run(["patch","--silent",dest,source_packet/"RoomEffect.patch"],check=True)
                compile(room,(product,),m)
        frozen=json.loads((HERE/"bindings.json").read_text())["room"]
        for m in ("Room","ScalarRead","RoomEffect","RoomSelection","AtEmit","RoomScalar","RoomWords"):
            for suffix in (".lean",".olean"):
                name=m+suffix
                assert digest((room/name).read_bytes())==frozen[name],name
        (p/"source").write_bytes(fixture)
        for mod in ("SharedFields","FoldFields","WordsLaw","FoldLaw","Owners","OwnerCases"):
            shutil.copyfile(HERE/(mod+".lean"),p/(mod+".lean"))
            compile(p,(room,product),mod)
        for mod in ("FoldLaw","Owners"):
            run(p,(room,product),"leanchecker",mod)
        for mod in ("FoldLaw","OwnerCases"):
            run(p,(room,product),"lean","--run",mod+".lean","source")
        if not args.study:
            return
        expected = []
        for mode in ("orig","list","inline","fold"):
            d=p/mode
            (d/PLACEMENT).parent.mkdir(parents=True)
            for module in ("Basic", "Layout", "ClassPages", "PathBytes", "ClassView", "InterpSection"):
                for facet in (product / PLACEMENT.parent).glob(module + ".*"):
                    (d / PLACEMENT.parent / facet.name).symlink_to(facet)
            (d/PLACEMENT).write_text(original if mode=="orig" else variant(original,mode))
            (d/"source").write_bytes(fixture)
            run(d,(product,),"lean","-DwarningAsError=true","-o",PLACEMENT.with_suffix(".olean"),"-c","Placement.c",PLACEMENT)
            if mode!="orig":
                shutil.copyfile(HERE/("EqFold.lean" if mode=="fold" else "EqList.lean"),d/"LocalEq.lean")
                compile(d,(product,),"LocalEq")
                run(d,(product,),"leanchecker","LocalEq")
            shutil.copyfile(HERE/"Probe.lean",d/"Probe.lean")
            run(d,(product,),"lean","--run","Probe.lean",str(d))
            actual=[digest((d/name).read_bytes()) for name in NAMES]
            if mode=="orig":
                expected=actual
                assert actual[:2] == ["729a1f08296ef9ae6f1f48b9b115dbc6641b622affc85848f27353cce131d466","c90d0bbb3d85c95c5e26328109872a954f3d65aaa289ea9a18d1e260559ff787"]
            assert actual==expected
            c=(d/"Placement.c").read_bytes()
            print(mode, "C lines/bytes",len(c.splitlines()),len(c),"five results",actual,flush=True)

if __name__ == "__main__":
    main()
