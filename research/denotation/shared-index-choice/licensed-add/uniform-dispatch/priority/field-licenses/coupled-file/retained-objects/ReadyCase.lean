import ReadyVerdict
import PrefixRelocations
import PrefixValidity
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport PrefixAdd Original2038
def main (files : List String) : IO Unit := do
  for file in files do
    let b ← IO.FS.readBinFile file
    let result : Except String (Bool × Bool) := do
      let ⟨some s,hs⟩ ← StoredNeeded.marked (pathNameSource b) | throw "original missing"
      let o ← original b "x".toUTF8 "out" file
      let ⟨_⟩ ← refused o.q s hs o.parsed.elf
      let reads ← objectProtectionAt b s (.ok [s.view.pht])
      let next ← original b "x".toUTF8 "out" file reads
      let m ← typed next.q
      let ⟨n⟩ ← namedFile next m
      let ⟨w⟩ ← m.geometry next.parsed
      let ⟨rel⟩ ← relocations next.q
      let ⟨_⟩ ← accepted next m n (w n.isValid) rel s hs
      return (true,true)
    IO.println (repr ((System.FilePath.mk file).fileName,result))
