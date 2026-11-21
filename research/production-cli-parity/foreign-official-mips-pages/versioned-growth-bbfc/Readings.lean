import Patchelf.Elf.ClassPathSlot
open Patchelf Patchelf.Elf ClassView

def loaded (src : ByteArray) := (do
  let v ← view src
  let worlds ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let values ← worlds.mapM fun (page,layers,origins) => do
    let roles ← origins.mapM fun origin => do
      let (_,rows) ← v.mappedDynamic src layers origin
      v.observeRelocationRows src (some layers) rows (fun _ _ table _ => table)
    return (page,roles)
  return values : Except String _)

def main (args : List String) : IO UInt32 := do
  let [source,target] := args | return 2
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile target
  let exact := (retainRuntimeRelocations src out).isOk
  let old := loaded src
  let fresh := loaded out
  let roles : List (Nat × List Nat) := match old with | .ok worlds => worlds.map fun (p,rs) => (p,rs.map Array.size) | .error _ => []
  let preserved := old.isOk && fresh.isOk && old.toOption == fresh.toOption
  let versions := (mipsPathVersions src).isOk && (mipsPathVersions src).toOption == (mipsPathVersions out).toOption
  let objects := (mipsPathObjects src).isOk && (mipsPathObjects src).toOption == (mipsPathObjects out).toOption
  IO.println s!"relocationGuard={exact}; loadedTables={preserved}; roles={reprStr roles}; versions={versions}; objects={objects}"
  return if exact && preserved && versions && objects then 0 else 1
