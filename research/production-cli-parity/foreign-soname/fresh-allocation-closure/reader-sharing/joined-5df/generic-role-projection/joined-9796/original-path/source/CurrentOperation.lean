import OriginalMeaning
open Patchelf.Elf.ClassView Patchelf.Elf.ClassView.StoredRunpath
def main (args : List String) : IO Unit := do
  match args with
  | ["set",req,source,dest] => do
    let bs ← IO.FS.readBinFile source
    IO.FS.writeBinFile dest (← IO.ofExcept (setClassPath bs req.toUTF8 false none 4096 false))
  | ["remove",source,dest] => do
    let bs ← IO.FS.readBinFile source
    IO.FS.writeBinFile dest (← IO.ofExcept (removePreferred bs))
  | _ => throw (IO.userError "expected set REQUEST SOURCE DEST or remove SOURCE DEST")
