import ForeignArgs
import ForeignCache
import Patchelf.Elf.NeededSpelling
import NoteByUse
open Patchelf.Elf Patchelf.Research.NeededPublic
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected ELF")
  let src ← IO.FS.readBinFile file
  let swap := replacements "libchoice.so".toUTF8 "other.so".toUTF8 "other.so".toUTF8 "libchoice.so".toUTF8
  let ws ← IO.ofExcept (NeededReplacement.occurrencePlan src swap)
  let a ← IO.ofExcept (cacheEvidence src ws)
  let b ← IO.ofExcept (ClassView.NoteSelectors.checked src ws)
  IO.println s!"{ws.length} source assignments; {a.val.length} cache-query spans; NOTE page/role groups {repr (b.val.map fun (page,roles) => (page,roles.map List.length))}"
