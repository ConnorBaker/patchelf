import OriginalResourceCommand
open Patchelf Patchelf.Elf CacheFitImage
def main (args : List String) : IO Unit := do
  let [file,req,expected] := args | throw (IO.userError "source, literal request and expected ordinary output required")
  let src ← IO.FS.readBinFile file
  let raw ← IO.FS.readBinFile req
  let some text := String.fromUTF8? raw | throw (IO.userError "invalid literal request")
  let ⟨out,_⟩ ← IO.ofExcept (qualifyCommand src text "out" file)
  unless out == (← IO.FS.readBinFile expected) do throw (IO.userError "complete native output differs")
  IO.println s!"source resources admitted; actual literal publication, validation, NOTE and path contract proved; {out.size} native bytes matched"
