import Candidate
open Patchelf Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [file,spelling,proofFile,ordinaryFile] := args | throw (IO.userError "expected four arguments")
  let src ← IO.FS.readBinFile file
  let accepted := ConstructRetag.realize src spelling.toUTF8
  if let some out := accepted then IO.FS.writeBinFile proofFile out.val
  let status ← runFlags ["--force-rpath","--set-rpath",spelling,"--output",ordinaryFile,file]
  IO.println s!"source={accepted.isSome} ordinary={status}"
