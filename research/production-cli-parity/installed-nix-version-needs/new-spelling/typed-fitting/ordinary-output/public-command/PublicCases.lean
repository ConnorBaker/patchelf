import FittingPublic
open Patchelf.Research.FittingCommand
def main (argv : List String) : IO Unit := do
  let [file,request] := argv | throw (IO.userError "input and request files required")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let ⟨_,a,_⟩ ← IO.ofExcept (qualified src text file "destination")
  IO.println s!"source-qualified flagFile --output destination: slot [{a.start},{a.stop}], words={a.words.length}"
