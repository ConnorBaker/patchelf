import ModeObjectRows
import StableView
open Patchelf.Elf ClassView StoredNeeded ModeVirtual
namespace ModeObjects
theorem sectionFields (h : HeaderSource src ws) (selected : view src=.ok v)
    (i : Nat) (valid : v.sections[i]?.isSome = true) :
    v.format.field (emit src ws) v.format.sectionTable (v.shBase i)=
      v.format.field src v.format.sectionTable (v.shBase i) := by
  have same : v=h.model := Except.ok.inj (selected.symm.trans h.source)
  subst v
  have bound : i<h.h .shnum := by
    simpa [HeaderSource.model,Fields.Columns.metadata,Fields.Columns.tabulate] using valid
  change h.f.field (emit src ws) h.f.sectionTable (h.h .shoff+i*h.f.sectionTable.size)=
    h.f.field src h.f.sectionTable (h.h .shoff+i*h.f.sectionTable.size)
  rw [←h.fits.sh]
  exact table_fields h.f h.f.sectionTable _ _ _ h.sectionKeep h.fits.sht h.fits.sh i bound

def locations (h : HeaderSource src ws) (selected : view src=.ok v) : Except String
    (PLift (objectLocations v (emit src ws)=objectLocations v src)) := do
  let f := v.format
  let cells (t : ClassView.Section) (j : Nat) := symSlots.map fun k => f.symbol.locate k (t.file.pos+j*f.symbol.size)
  if tables : ∀ i : Fin v.sections.size, let t := v.sections[i]; t.kind=2 ∨ t.kind=11 →
      ∀ j : Fin (t.file.len/f.symbol.size), Licensed src ws (cells t j) then
    return ⟨by
      apply objectLocations_eq false v src (emit src ws) emit_size (2^32) false (fun _ _ => false) (fun _ _ => false)
      · exact sectionFields h selected
      · intro t i mem kind j lt k hk
        have el := Array.mem_zipIdx' mem
        have keep : Licensed src ws (cells t j) := by
          rw [el.2] at kind lt ⊢
          exact tables ⟨i,el.1⟩ kind ⟨j,lt⟩
        let area := f.symbol.locate k (t.file.pos+j*f.symbol.size)
        have cell : area ∈ cells t j := List.mem_map_of_mem hk
        exact area.read_congr (emit_read keep cell) (keep.2 area cell).1 emit_size f _ _ (Nat.le_refl _) (Nat.le_refl _)
      · intros; rfl⟩
  throw "original object symbol field conflicts with tag writes"
end ModeObjects
#print axioms ModeObjects.locations
