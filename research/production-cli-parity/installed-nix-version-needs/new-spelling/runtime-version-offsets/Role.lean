import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [srcFile,badFile,output] := args | throw (IO.userError "arguments")
  let bytes ← IO.FS.readBinFile srcFile
  let pe ← IO.ofExcept <| (parse bytes).mapError reprStr
  let e := pe.elf
  let v ← IO.ofExcept <| (Adapter.ofElfFile e).mapError reprStr
  let some rows := e.dynamic | throw (IO.userError "dynamic")
  let some entry := rows.find? (·.isRpathish) | throw (IO.userError "path")
  let some idx := e.verneedIdx | throw (IO.userError "verneed")
  let some ver := e.sections[idx]? | throw (IO.userError "verneed section")
  IO.println s!"nominalMapping={hasSectionMapping e ver} exclusive={repr (exclusivePathAt? bytes e v entry none (some "$ORIGIN/providers".toUTF8))}"
  let some source ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "source")
  let (first,area)::_ ← IO.ofExcept (MappedPathSet.pools bytes source) | throw (IO.userError "no pool")
  let some old := (StringTable.mk first.pool).lookup entry.value.toNat | throw (IO.userError "path")
  match MappedPathSet.versionSlot bytes area entry.value.toNat old "$ORIGIN/providers".toUTF8 with
  | .ok _ => IO.println "slot=ok"
  | .error msg => IO.println s!"slot={msg}"
  let bad ← IO.FS.readBinFile badFile
  IO.println s!"worlds={source.worlds.map Prod.fst}"
  match PathOccurrences.check bytes source "$ORIGIN/providers".toUTF8 false bad with
  | .ok _ => IO.println "unchecked comparison=ok"
  | .error why => IO.println ("unchecked comparison="++why)
  let opts : FlagArgs := { values := [("--set-rpath",.inr "$ORIGIN/providers".toUTF8)] }
  try IO.FS.writeBinFile output (← ordinaryPathOutput opts {} bytes true); IO.println "ordinary typed produced"
  catch e => IO.println ("ordinary typed refused "++toString e)
