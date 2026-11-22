import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI

def main (args : List String) : IO UInt32 := do
  let [mode,file,text,dest] := args | throw (IO.userError "mode file request dest")
  if mode == "ordinary" then return ← runFlags ["--set-rpath",text,"--output",dest,file]
  if mode == "validate" then return ← cmdRoot.validate ["validate",file]
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let raw := text.toUTF8
  let a : FlagArgs := {values := [("--set-rpath", .inr raw), ("--output", .inl dest)], files := #[file]}
  let opts : Options := {outputPath := some dest}
  if mode == "prefer" then
    let out ← preferredPathOutput a opts src
    let result ← IO.ofExcept (pathOrNeededBytes a opts src out)
    commitPrepared a opts file src result
    return 0
  if mode == "exclusive" then
    let v ← IO.ofExcept ((Adapter.ofElfFile pe.elf).mapError reprStr)
    let #[row] := (pe.elf.dynamic.getD #[]).filter (·.isRpathish) | throw (IO.userError "ambiguous")
    let some (bounds,slot) := exclusiveSlotFrom? src pe.elf v row none (some raw) | throw (IO.userError "ineligible")
    IO.println s!"range {bounds}, version slot {slot.isSome}"
    return 0
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let (r,p)::_ ← IO.ofExcept (MappedPathSet.pools src s) | throw (IO.userError "no pool")
  let some (_,i) := r.rows.find? (fun row => pathTag row.1) | throw (IO.userError "no path")
  let some old := (StringTable.mk r.pool).lookup i | throw (IO.userError "no old")
  let slot ← IO.ofExcept (MappedPathSet.versionSlotFrom src p i old raw)
  let out ← IO.ofExcept (slot.val.convert 29)
  let _ ← IO.ofExcept (MappedPathSet.check src s raw false out)
  let _ ← IO.ofExcept ((validateBytes out).mapError (fun e => e.message))
  IO.println s!"stop {slot.val.stop}, intersecting spans {slot.val.reads.eraseDups.map (fun t => (t.pos,t.len))}"
  IO.FS.writeBinFile dest out
  return 0
