"""Recover the two rejected Flags-only VM alternatives from the measured candidate."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import runpy

HERE=Path(__file__).resolve().parent
C=runpy.run_path(str(HERE/"cases.py"))

def sources(selected):
    owner="""  let f := s.view.format
  let ends := objects.filterMap fun obj => do
    let tab ← s.view.sections[obj.table]?
    guard (f.field src f.symbol (tab.file.pos+obj.symbol*f.symbol.size) .link == index)
    return obj.memory.pos+obj.memory.len-old.addr
  let endAt := dynamicStorageEnd active ends"""
    spatial="""  let reached := relativeReads old.file (objects.filterMap (·.file))
  let endAt := dynamicStorageEnd active reached"""
    spatial_def=selected.replace("(active : Nat) (ends : List Nat)","(active : Nat) (objects : List ClassView.Span)")
    spatial_def=spatial_def.replace("(active :: ends).max","(active :: objects.map (fun r => r.pos+r.len)).max")
    spatial_def=spatial_def.replace(owner,spatial)
    exact=selected.replace("let extent := Layout.roundUp endAt Layout.dynEntrySize","let extent := endAt")
    assert C["sha"](spatial_def.encode())=="78016e5bc1c0b963382f581315b37049f64d536261521481eccd8e00dd3c2797"
    return {"physicalOverlap":spatial_def,"unaligned":exact}

def compare(sdk,prefix):
    rel=Path("Patchelf/CLI/Flags.lean")
    outcomes={}
    for tag,text in sources((prefix/rel).read_text()).items():
        with tempfile.TemporaryDirectory(prefix="elf-storage-alternative-") as tmp:
            work=Path(tmp)
            lib=work/"lib"
            for f in prefix.rglob("*"):
                if f.is_file() and not str(f.relative_to(prefix)).startswith(("Patchelf/CLI/Flags.","Patchelf/Main.")):
                    dest=lib/f.relative_to(prefix)
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    if f.stat().st_dev==dest.parent.stat().st_dev:os.link(f,dest)
                    else:shutil.copyfile(f,dest)
            (lib/rel).write_text(text)
            shutil.copyfile(prefix.parent/"version",work/"version")
            env=os.environ|{"LEAN_PATH":str(lib)}
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel],cwd=lib,env=env,check=True)
            rows=C["make"](work)
            names=["peer-null","peer-null-mark"] if tag=="physicalOverlap" else ["width39","width40","width41","width96","width120"]
            outcomes[tag]={"flags":C["sha"](text.encode()),"normalCases":C["cli"](work,sdk,lib,{n:rows[n] for n in names})}
    return outcomes
