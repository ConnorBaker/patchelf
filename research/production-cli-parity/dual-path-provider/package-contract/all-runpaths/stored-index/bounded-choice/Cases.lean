import Bound
open Patchelf.Elf StoredNeeded PackageRpath.Stored

def main : IO Unit := do
  let p := ((ByteArray.mk (Array.replicate 330 0)).set! 73 90).set! 328 90
  let s : Site := ⟨false,⟨0,2⟩,⟨p⟩,⟨p⟩⟩
  for (cur, enabled, want) in [(72,[73,328],73),(328,[73,328],328),(72,[328],328),(72,[73],73)] do
    let actual := pick s "Z".toUTF8 cur enabled.contains
    unless actual == some want do throw (IO.userError s!"unexpected {actual}")
    IO.println s!"current={cur}, eligible={enabled}, selected={want}"
