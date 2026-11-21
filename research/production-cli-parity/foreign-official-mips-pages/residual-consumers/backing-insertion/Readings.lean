import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
def snapshots (v : View) (bs : ByteArray) := (do
  let worlds ← phtWorlds v (fun i => v.format.field bs v.format.program (v.phBase i)) .both
  worlds.mapM fun (page,layers,origins) => do
    let seen ← origins.mapM fun origin => do
      let (base,rows) ← v.mappedDynamic bs layers origin
      let (pool,strings) ← v.mappedPool bs layers rows
      let physical ← v.runtimeOrigin (some layers) bs pool strings.size
      let tables ← v.observeRelocationRows bs (some layers) rows (fun _ addr table _ => (addr,table.records.size))
      return (origin,base,pool,physical,tables,mipsDebugWord v.format base rows)
    return (page,seen) : Except String _)
def inspect (src out : ByteArray) : Except String String := do
  let old ← view src
  let new ← view out
  let a ← snapshots old src
  let b ← snapshots new out
  let reloc := retainRuntimeRelocations src out
  let versions := (← mipsPathVersions src) == (← mipsPathVersions out)
  let objects := (← mipsPathObjects src) == (← mipsPathObjects out)
  return s!"relocations={reprStr reloc}; versions={versions}; objects={objects}; source={reprStr a}; target={reprStr b}"
def main (args : List String) : IO Unit := do
  let [src,out] := args | throw (IO.userError "two paths required")
  IO.println (reprStr (inspect (← IO.FS.readBinFile src) (← IO.FS.readBinFile out)))
