import StructuralPolicy
import TypedFile
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport PrefixAdd Original2038
def main (files : List String) : IO Unit := do
  for path in files do
    let src ← IO.FS.readBinFile path
    let res : Except String (Bool × Bool × Except String Bool) := do
      let ⟨some s,hs⟩ ← StoredNeeded.marked (pathNameSource src) | throw "original missing"
      let rights ← objectProtectionAt src s (.ok [s.view.pht])
      let o ← original src "x".toUTF8 "out" path rights
      let ⟨t,ht⟩ ← reopen o.q (image o.q s hs) rfl
      let law := CoupledPolicy.source o.q s t ht
      return (appendNoDefs t,policies t==policies s, (fun _ => true) <$> law)
    IO.println (repr ((System.FilePath.mk path).fileName,res))
