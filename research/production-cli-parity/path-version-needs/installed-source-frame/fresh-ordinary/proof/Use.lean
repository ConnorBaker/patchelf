import FreshFile
open Patchelf.Research.FreshPath

def main (args : List String) : IO Unit := do
  let [input,request] := args | throw (IO.userError "expected ELF file and UTF-8 request file")
  let src ← IO.FS.readBinFile input
  let text ← IO.FS.readFile request
  let _ ← IO.ofExcept (original src text {})
  IO.println "source-qualified for actual replacePathRowsBytes and emitted pool"
