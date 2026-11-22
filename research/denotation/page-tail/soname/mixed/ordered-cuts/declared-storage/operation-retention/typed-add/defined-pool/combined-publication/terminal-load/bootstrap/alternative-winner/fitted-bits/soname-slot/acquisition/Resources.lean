import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  let sites ← IO.ofExcept (pools src s)
  let some (r,area) := sites.head? | return 4
  let some (_,index) := r.rows.find? (fun row => pathTag row.1) | return 5
  let selected := area.pos+index
  let path := pathNameReads s sites
  IO.println (reprStr ((path.filter fun a => a.pos ≤ selected && selected < a.pos+a.len).eraseDups.map fun a => (a.pos,a.len)))
  let symbol := s.symbolRefs.map fun (_,p,ns) =>
    (p.pos,ns.map (Option.map fun (n : Nat × ByteArray) => (n.1,String.fromUTF8! n.2)))
  IO.println (reprStr symbol)
  return 0
