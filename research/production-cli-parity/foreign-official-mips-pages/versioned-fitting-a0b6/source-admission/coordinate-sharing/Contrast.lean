import FittingRoles
open Patchelf.Elf ClassView StoredNeeded MipsStationary Patchelf.Research.Soname
def inspect (src : ByteArray) : Except String (String × String) := do
  let text := "$ORIGIN/libs".toUTF8
  let ⟨v,h⟩ ← marked (view src)
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let rows ← v.format.rows src dyn.file
  let i ← replacementRow rows ⟨pool.file.bytes src⟩ none text
  let ix := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value
  let some name := (StringTable.mk (pool.file.bytes src)).lookup ix | throw "bad source"
  let ws := W src pool.file ix name.size text
  let result {α : Type} (r : Except String α) := match r with | .ok _ => "ok" | .error e => e
  return (result (readRoles src text v h ix name.size),
      result (qualifyProjection v src ws (fun a => a.map fun (tag,bytes) => if pathTag tag then (15,visible text) else (tag,bytes)) id h))
def main (files : List String) : IO Unit := do
  for f in files do
    IO.println s!"{System.FilePath.fileName f} {repr (inspect (← IO.FS.readBinFile f))}"
