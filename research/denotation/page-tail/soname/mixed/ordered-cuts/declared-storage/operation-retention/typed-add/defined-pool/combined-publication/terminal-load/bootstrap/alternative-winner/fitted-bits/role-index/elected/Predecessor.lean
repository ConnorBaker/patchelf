import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  let (r,p)::_ ← IO.ofExcept (pools src s) | return 4
  let some (_,i) := r.rows.find? (fun x => pathTag x.1) | return 4
  let some old := (StringTable.mk r.pool).lookup i | return 5
  let q ← IO.ofExcept (versionSlotFrom src p i old "x".toUTF8)
  let out ← IO.ofExcept (q.val.convert 29)
  let checked ← IO.ofExcept (check src s "x".toUTF8 false out)
  IO.println s!"inplace {out.size} checked={checked == out} stop={q.val.stop}"
  return 0
