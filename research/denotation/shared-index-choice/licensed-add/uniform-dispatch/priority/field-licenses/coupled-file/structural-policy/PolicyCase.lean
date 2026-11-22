import StructuralPolicy
import TypedFile
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport PrefixAdd Original2038
def main (files : List String) : IO Unit := do
  let (first,files) := if files.head?=some "--first" then (true,files.drop 1) else (false,files)
  for path in files do
    let src ← IO.FS.readBinFile path
    let res : Except String (Bool × Bool × Except String Bool) := do
      let ⟨some s,hs⟩ ← StoredNeeded.marked (pathNameSource src) | throw "original missing"
      let ⟨_,q⟩ ← (if first then do
        let q ← offer src "$ORIGIN:x".toUTF8 []
        pure ⟨_,q⟩ else do
        let rights ← objectProtectionAt src s (.ok [s.view.pht])
        let o ← original src "x".toUTF8 "out" path rights
        pure ⟨_,o.q⟩ : Except String ((text : ByteArray) × Offer src text))
      let ⟨t,ht⟩ ← reopen q (image q s hs) rfl
      let law := CoupledPolicy.source q s t ht
      return (appendNoDefs t,policies t==policies s, (fun _ => true) <$> law)
    IO.println (repr ((System.FilePath.mk path).fileName,res))
