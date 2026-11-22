import StorageLaw
open Patchelf Elf CLI ClassView MappedPathSet Encoder
namespace DynamicStorage

/-- Original allocated objects whose symbol's actual st_shndx names the selected section. -/
def endsAt (src : ByteArray) (s : PathNameSource) (d base : Nat) (objects : List ObjectLocation) :=
  let f := s.view.format
  objects.filterMap fun obj => do
    let table ← s.view.sections[obj.table]?
    guard (f.field src f.symbol (table.file.pos+obj.symbol*f.symbol.size) .link == d)
    return obj.memory.pos+obj.memory.len-base

theorem incumbent (src : ByteArray) (s : PathNameSource) (layout : ElfFile)
    (d : Nat) (old : ClassView.Section) (placed : Elf.Section) (objects : List ObjectLocation)
    (source : s.view.sections[d]?=some old) (selected : layout.sections[d]?=some placed)
    (elected : pathObjects src s=.ok objects)
    (fit : ∀ e ∈ endsAt src s d old.addr objects, e ≤ placed.encodedSize) (physical : List Span) :
    encodePathStorage src s layout d physical=.ok (encodeBody layout) := by
  have upper := (covers placed.encodedSize _ _).mpr ⟨Nat.le_refl _,fit⟩
  have lower := ((covers placed.encodedSize _ (endsAt src s d old.addr objects)).mp (Nat.le_refl _)).1
  have endEq := Nat.le_antisymm upper lower
  unfold encodePathStorage
  simp only [source,selected]
  split
  · rfl
  · simp only [elected,bind,Except.bind]
    change (if dynamicStorageEnd placed.encodedSize (endsAt src s d old.addr objects) == placed.encodedSize
       then _ else _) = _
    rw [endEq]
    simp only [beq_self_eq_true,if_true];rfl

end DynamicStorage
