import Patchelf.Elf.ClassObjects
open Patchelf.Elf ClassView

private def observed (src : ByteArray) : Except String (List String) := do
  let v ← view src
  let f := v.format
  let p := fun i => f.field src f.program (v.phBase i)
  let loads := (List.range v.segments.size).filter fun i => p i .kind == 1
  let objects ← objectLocations v src
  let watched := objects.filter fun o => o.table == 25 && (o.symbol == 47 || o.symbol == 50)
  watched.mapM fun obj => do
    let some field := obj.file | throw "object lacks file bytes"
    let some table := v.sections[obj.table]? | throw "missing symbol table"
    let owner := f.field src f.symbol (table.file.pos+f.symbol.size*obj.symbol) .link
    let offsets ← [4096,16384,65536].mapM fun page =>
      initialOffset (loads.map fun i => loadPages page (p i)) src.size obj.memory.pos
    unless offsets.all (· == some field.pos) && obj.memory.len == 1 && field.len == 1 do
      throw "original coordinate differs from re-elected mappings"
    return s!"{obj.table}/{obj.symbol} section={owner} va={obj.memory.pos} origin={field.pos} byte={repr (src[field.pos]?)}"

def main (args : List String) : IO Unit := do
  for file in args do
    let result ← IO.ofExcept (observed (← IO.FS.readBinFile file))
    IO.println s!"{System.FilePath.mk file |>.fileName}: {result}"
