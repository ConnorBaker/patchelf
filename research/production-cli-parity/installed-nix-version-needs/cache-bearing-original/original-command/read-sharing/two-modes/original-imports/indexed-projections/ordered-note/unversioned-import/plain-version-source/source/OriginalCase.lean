import PlainAdmission
open Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  let [file,ordinary,forced] := args | throw (IO.userError "original and two independently pinned mode outputs required")
  let src ← IO.FS.readBinFile file
  for (mode,expected) in [(false,ordinary),(true,forced)] do
    let plan ← IO.ofExcept (PlainVersions.admitted mode src "." "dst" file)
    let planned := emit src plan.val
    unless planned == (← IO.FS.readBinFile expected) do throw (IO.userError "qualified public output differs")
    IO.println s!"originalSet certified, force={mode}, original words={plan.val.length}, public bytes={planned.size}"
