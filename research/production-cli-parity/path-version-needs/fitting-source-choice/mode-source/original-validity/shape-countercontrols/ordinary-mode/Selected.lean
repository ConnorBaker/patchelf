import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "file text")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  match storedMode? src text.toUTF8 pe.elf true with
  | none => IO.println "declined"
  | some out => IO.println s!"selected {repr ((List.range src.size).filter fun k => src[k]? != out[k]?)}"
