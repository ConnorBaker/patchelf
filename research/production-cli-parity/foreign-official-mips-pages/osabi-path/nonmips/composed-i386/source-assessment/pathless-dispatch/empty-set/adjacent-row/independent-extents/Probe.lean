import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def main (args : List String) : IO Unit := do
  let [a,b,tag] := args | throw (IO.userError "source output tag")
  let src ← IO.FS.readBinFile a
  let out ← IO.FS.readBinFile b
  let checked : Except String _ := do
    let old ← view src
    let fresh ← view out
    let dyn ← old.section src ".dynamic"
    let s ← fresh.section out ".dynamic"
    let os := (← osPathPayloads src) == (← osPathPayloads out)
    let objects := (← i386PathObjects src) == (← i386PathObjects out)
    let imports := (← i386Imports src) == (← i386Imports out)
    let rel := (retainRuntimeRelocations src out).isOk
    let path := (checkPathStringRoles src out (some (tag.toNat!,"$ORIGIN/libs".toUTF8)) [] pathStringTag).isOk
    need (os && objects && imports && rel && path) "changed public observer"
    return (dyn.file.len,s.file.len,(← fresh.stringRoles out pathStringTag).length)
  IO.println (repr checked)
