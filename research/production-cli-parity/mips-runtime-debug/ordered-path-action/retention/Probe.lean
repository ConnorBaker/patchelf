import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView
def status (x : Except String α) : String :=
  match x with
  | .ok _ => "ok"
  | .error e => e
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let result := do
      let v ← view src
      let (patch,reads) ← mipsModePlan v src "/nonexistent".toUTF8 29
      let proposed ← DynamicRows.write src patch []
      let versions ← mipsPathVersions src
      let freshVersions ← mipsPathVersions proposed
      let objects ← mipsPathObjects src
      let freshObjects ← mipsPathObjects proposed
      return (status (DynamicRows.write src patch reads),src == proposed,
        versions == freshVersions, objects == freshObjects,
        status (retainRuntimeRelocations src proposed),status (retainMipsRoles src proposed (some (setPathRefs 29 none))))
    IO.println (path,repr result)
