import Editor.Dynamic
open Editor Dynamic
def main (argv : List String) : IO Unit := do
  let [src,name,out] := argv | throw (IO.userError "requires source, pathname, output")
  let target ← IO.ofExcept (edit (← IO.FS.readBinFile src) (setSearchPath false name.toUTF8))
  IO.FS.writeBinFile out target
