import Patchelf.Elf.ClassPathSlot
open Patchelf Patchelf.Elf ClassView

def main (args : List String) : IO UInt32 := do
  let [source,target,tag,text] := args | return 2
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let inspect : Except String Unit := do
    retainMipsRoles src out (some fun rows => rows.map fun (k,v) =>
      if pathTag k then (tag.toNat!,text.toUTF8) else (k,v))
    need ((← mipsPathVersions src) == (← mipsPathVersions out)) "version or symbol difference"
    need ((← mipsPathObjects src) == (← mipsPathObjects out)) "initial object difference"
    retainRuntimeRelocations src out
  match inspect with
  | .ok () => IO.println "requested roles and retained versions, symbols, objects, relocations agree"; return 0
  | .error msg => IO.eprintln msg; return 1
