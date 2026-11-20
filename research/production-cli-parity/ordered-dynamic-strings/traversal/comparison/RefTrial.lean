import Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView.RefTrial

def old (pool : ByteArray) (rows : Array (Nat × Nat)) :
    Except String (Array (Nat × ByteArray)) := do
  let table : StringTable := ⟨pool⟩
  let mut refs := #[]
  for (tag,value) in rows do
    if tag == 1 || tag == 14 || tag == 15 || tag == 29 then
      let some str := table.lookup value | throw "invalid dynamic string"
      refs := refs.push (tag,str)
  return refs
def fused (pool : ByteArray) (rows : Array (Nat × Nat)) :=
  rows.filterMapM fun row => if stringRefTag row.1 then some <$> readRef pool row else pure none

end Patchelf.Elf.ClassView.RefTrial
