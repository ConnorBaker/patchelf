import Patchelf.Elf.RuntimePathStop
open Patchelf.Elf Patchelf.Elf.ClassView

def pageNames (bs : ByteArray) : Except String (List (Nat × Nat × Nat × Array (Option ByteArray))) := do
  let v ← view bs
  let f := v.format
  let mut result := []
  for (page,layers,origins) in (← phtWorlds v (fun i => f.field bs f.program (v.phBase i)) .both) do
    for origin in origins.eraseDups do
      let (_,rows) ← v.mappedDynamic bs layers origin
      let symVA ← dynamicValue rows 6 "symbol coordinates" "no symbol table"
      let i ← uniqueIndex v.sections (fun s => s.kind == 11 && s.addr == symVA) "declared DYNSYM"
      let some s := v.sections[i]? | throw "missing declaration"
      let table ← v.runtimeOrigin (some layers) bs symVA s.file.len
      let (_,pool) ← v.mappedPool bs layers rows
      result := (page,origin,table.pos,← StoredRunpath.names f (table.bytes bs) pool) :: result
  return result

def main (args : List String) : IO Unit := do
  for file in args do
    for (page,origin,table,ns) in (← IO.ofExcept (pageNames (← IO.FS.readBinFile file))) do
      IO.println s!"{file}\t{page}\t{origin}\t{table}\t{reprStr (ns.map (Option.map String.fromUTF8!))}"
