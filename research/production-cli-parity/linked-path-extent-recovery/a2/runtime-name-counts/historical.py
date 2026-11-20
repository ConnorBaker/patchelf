"""Elaborate historical producers themselves and check the two unchanged defaults."""
import argparse
from pathlib import Path
import subprocess
p=argparse.ArgumentParser()
p.add_argument("--repo",type=Path,required=True)
p.add_argument("--output",type=Path,required=True)
a=p.parse_args()
def prior(file,first,next_):
    src=subprocess.check_output(["git","-C",a.repo,"show","31d2218a1f6f4092dcce8285cb91d019e9a24b68:lean/Patchelf/Elf/"+file+".lean"],text=True)
    return src[src.index(first):src.index(next_,src.index(first))]
g=prior("MappedVersym","def gnuLookup ","/-- SysV chains").replace("def gnuLookup","def historicalGNU")
r=prior("ClassPlacement","def View.observeRelocationRows ","/-- The main executable").replace("def View.observeRelocationRows","def View.historicalRows")
src="import Patchelf.Elf.RuntimeNameCounts\nnamespace Patchelf.Elf.MappedVersym\nopen ClassView StoredNeeded\n"+g+"""
theorem historical32 (f : Format) (read : Nat → Nat → Except String ByteArray) (addr limit : Nat) :
    historicalGNU f read addr limit = gnuLookup f read addr limit := rfl
#print axioms historical32
end Patchelf.Elf.MappedVersym
namespace Patchelf.Elf.ClassView
"""+r+"""
theorem historical_operands (v : View) (bs : ByteArray) (world : Option (List LoadPages))
    (rows : Array (Nat × Nat)) (observe : Format → Nat → RelocationTable → Array InitialWord → α) :
    v.historicalRows bs world rows observe = v.observeRelocationRows bs world rows observe := rfl
#print axioms historical_operands
end Patchelf.Elf.ClassView
"""
a.output.write_text(src)
