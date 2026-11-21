import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def report (src out : ByteArray) (ip text : ByteArray) (tag : Nat) : Except String String := do
  let old ← view src
  let new ← view out
  let worlds ← interpreterWorlds old src
  let fresh ← interpreterWorlds new out
  let shape := (← mipsPathObjects src) == (← mipsPathObjects out)
  let versions := (← mipsPathVersions src) == (← mipsPathVersions out)
  let changes := fun (rows : Array (Nat × ByteArray)) => rows.map fun (k,x) =>
    if pathTag k then (tag,InterpSection.visible text) else (k,x)
  retainMipsRoles src out (some changes)
  retainRuntimeRelocations src out
  let p ← new.kernelInterpreter out
  need (shape && versions && p == InterpSection.visible ip && worlds.all fresh.contains) "changed retained reading"
  return s!"original pages {worlds}; published pages {fresh}; path, debugger, object, version, relocation and interpreter readings passed"

def main (args : List String) : IO Unit := do
  let [src,dst,ip,text,tag] := args | throw (IO.userError "expected five arguments")
  IO.println (← IO.ofExcept (report (← IO.FS.readBinFile src) (← IO.FS.readBinFile dst)
    ip.toUTF8 text.toUTF8 tag.toNat!))
