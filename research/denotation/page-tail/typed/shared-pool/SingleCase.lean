import SingleTail
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [file,text,which,dest] := args | throw (IO.userError "source request zone dest")
  let b ← IO.FS.readBinFile file
  let out ← IO.ofExcept (SingleTail.realize b text.toUTF8 (if which=="enrolled" then [⟨1500,1⟩] else []))
  IO.FS.writeBinFile dest out
