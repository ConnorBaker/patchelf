import PublicFile
open Patchelf Elf ClassView Fields Patchelf.Research.Growth
def main (args : List String) : IO Unit := do
  let [file,text,dest] := args | throw (IO.userError "input raw-request-file expected-output")
  let src ← IO.FS.readBinFile file
  let raw ← IO.FS.readBinFile text
  let ⟨out,_⟩ ← IO.ofExcept (verifiedFile src raw 4096)
  unless (← IO.ofExcept (setClassPath src raw true none 4096 false)) == out do throw (IO.userError "different public result")
  let clean ← IO.ofExcept (mipsPathSource (← IO.ofExcept (view src)) src false)
  IO.FS.writeBinFile dest out
  IO.println (src.size,out.size,src != clean)
