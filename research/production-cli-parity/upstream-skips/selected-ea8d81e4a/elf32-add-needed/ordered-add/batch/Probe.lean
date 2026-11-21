import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI OrderedAdd
def result {α : Type} (e : Except String α) : String := match e with | .error msg => msg | .ok _ => "ok"
def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    let pool ← IO.ofExcept (v.section src ".dynstr")
    let table := StringTable.mk (pool.file.bytes src)
    for names in [["libfoo.so"],["libbar.so","libfoo.so"]] do
      let n := names.map String.toUTF8
      let h := n.head!
      IO.println s!"{path} {names} stored={n.map fun x => (List.range pool.file.len).find? fun i => table.lookup i == some x} old={result (addDynamicNeededBytes src n 4096 false)} compact={result (prepareLayout src h 4096 true n.tail!)} sparse={result (prepareLayout src h 4096 false n.tail!)}"
