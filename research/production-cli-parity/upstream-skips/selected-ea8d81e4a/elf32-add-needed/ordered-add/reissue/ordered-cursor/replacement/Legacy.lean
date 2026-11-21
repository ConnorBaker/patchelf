import ProjectChangedFile
import ReplaceSource
open Patchelf.Elf StoredNeeded VersionWord.Joint ClassView.NeededRoleRows
#eval show IO Unit from do
 for n in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2"] do
  let src ← IO.FS.readBinFile n
  let result := do
    let s ← ReplaceSource.stored src [("libfoo.so".toUTF8,"libbar.so".toUTF8)]
    let o ← owner src
    let ⟨valid⟩ ← needProof (Licensed src s.words []) "unlicensed"
    let _ ← MixedStorage.whole src s.words o valid
    return ()
  IO.println s!"{n} {repr result}"
