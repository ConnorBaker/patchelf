import Patchelf.Elf.MappedRequirements

open Patchelf.Elf

def main (args : List String) : IO Unit := do
  let [source, target] := args | throw (IO.userError "expected source and target")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile target
  IO.ofExcept (MappedRequirements.check src dst [("libchoice.so".toUTF8, "other.so".toUTF8)])
