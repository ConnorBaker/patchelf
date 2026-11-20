import NoteFrameCapture
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "installed true input")
  let src ← IO.FS.readBinFile path
  let old ← IO.ofExcept (roleNotes src)
  let out ← IO.ofExcept (roleNotes (emit src [(⟨612,4⟩,encode ⟨false,false⟩ 4 31)]))
  unless old != out do throw (IO.userError "NOTE descriptor unexpectedly equal")
  IO.println "changed build-ID word alters actual roleNotes"
