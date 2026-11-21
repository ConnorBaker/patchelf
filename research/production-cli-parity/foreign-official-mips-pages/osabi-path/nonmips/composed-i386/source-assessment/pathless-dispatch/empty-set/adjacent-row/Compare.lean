import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
private def reads (src out : ByteArray) (tag : Nat) := do
  let v ← view src
  let u ← view out
  let old ← v.stringRoles src pathStringTag
  let fresh ← u.stringRoles out pathStringTag
  let ok := fresh == old.map (fun (rs : Array (Nat × ByteArray)) => rs.push (tag,"$ORIGIN/libs".toUTF8))
  let objects := (← i386PathObjects src) == (← i386PathObjects out)
  let imports := (← i386Imports src) == (← i386Imports out)
  let relocs := (retainRuntimeRelocations src out).isOk
  let dyn ← u.section out ".dynamic"
  return (old.length,ok,(checkPathStringRoles src out (some (tag,"$ORIGIN/libs".toUTF8)) [] pathStringTag).isOk,objects,imports,relocs,dyn.file.len)
def main (args : List String) : IO Unit := do
  let [a,b,t] := args | throw (IO.userError "source output tag")
  IO.println (repr <| reads (← IO.FS.readBinFile a) (← IO.FS.readBinFile b) t.toNat!)
