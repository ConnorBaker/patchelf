import FittingQualifiedRun
open Patchelf.Elf ClassView StoredNeeded Patchelf.Research.FittingCommand
def main (args : List String) : IO Unit := do
  let [file,dest,request,expected] := args | throw (IO.userError "FILE DEST REQUEST EXPECTED")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readFile request
  let ⟨_,a,_⟩ ← IO.ofExcept (qualifiedRun src text file dest)
  let out := emit src a.words
  let reference ← IO.FS.readBinFile expected
  unless src != out && out == reference do throw (IO.userError "singleton differs from normal 9e output")
  IO.println s!"admitted=true words={a.words.length} bytes={out.size} changed=true normal=true"
