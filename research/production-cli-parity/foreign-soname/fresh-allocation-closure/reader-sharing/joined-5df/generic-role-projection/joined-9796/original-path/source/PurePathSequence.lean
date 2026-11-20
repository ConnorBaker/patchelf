import OriginalMeaning
open Patchelf.Elf.ClassView StoredRunpath

def main (args : List String) : IO Unit := do
  let [src,middle,removed,repeated] := args | throw (IO.userError "expected four filenames")
  let mid ← IO.ofExcept (setClassPath (← IO.FS.readBinFile src) "libc.so.6".toUTF8 false none 4096 false)
  IO.FS.writeBinFile middle mid
  let fin ← IO.ofExcept (removePreferred (← IO.FS.readBinFile middle))
  IO.FS.writeBinFile removed fin
  let again ← IO.ofExcept (removePreferred (← IO.FS.readBinFile removed))
  IO.FS.writeBinFile repeated again
  unless fin == again do throw (IO.userError "second removal changed output")
