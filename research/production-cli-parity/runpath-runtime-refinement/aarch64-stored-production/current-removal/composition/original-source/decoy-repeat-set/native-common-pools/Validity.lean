import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for file in args do
    let path := System.FilePath.mk file
    let some folder := path.parent >>= (·.fileName) | throw (IO.userError "case folder")
    let src ← IO.FS.readBinFile path
    IO.println s!"{folder}/{path.fileName.getD ""}\t{(validateBytes src).isOk}"
