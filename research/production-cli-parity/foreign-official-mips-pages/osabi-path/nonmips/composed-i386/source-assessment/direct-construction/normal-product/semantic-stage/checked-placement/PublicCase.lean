import GroupedConstruction
import Patchelf.Elf.SourceInsertion.CheckedData
open Patchelf Elf ClassView
def runObservedCommand (args : List String) : IO Unit := do
  let [file,out,abi,mode] := args | throw (IO.userError "input output ABI mode")
  let src ← IO.FS.readBinFile file
  let linux := abi=="Linux"
  let force := mode=="force"
  let raw := "$ORIGIN/libs"
  match I386Construction.mainCommand src raw linux force with
  | .error why => IO.println ("error "++why)
  | .ok x => IO.FS.writeBinFile out x.val; IO.println "ok"
private def exercise : IO Unit := do
  let some args ← IO.getEnv "I386_PUBLIC_CASE" | throw (IO.userError "missing arguments")
  runObservedCommand (args.splitOn "\n")
#eval exercise
