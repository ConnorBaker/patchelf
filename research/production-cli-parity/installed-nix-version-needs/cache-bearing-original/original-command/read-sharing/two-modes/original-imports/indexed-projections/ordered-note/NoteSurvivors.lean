import CrossVersionSections
import OrderedRoots

open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection

namespace CacheRoles

/-- Section roots observed by the linked VERNEED reader after deleting one original NOTE.
    The second view and its count fields are projections from the original bytes and writes. -/
structure NoteSurvivors (src : ByteArray) (ws : Words) (old new : View) (n : Nat) : Prop where
  index : n < old.sections.size
  size : new.sections.size + 1 = old.sections.size
  note : (old.sections[n]'index).kind = 7
  kept : ∀ j (hj : j < new.sections.size),
    let i := if j < n then j else j + 1
    let a := old.sections[i]'(by change (if j < n then j else j + 1) < old.sections.size; split <;> omega)
    let b := new.sections[j]
    (b.kind = 0x6ffffffe ↔ a.kind = 0x6ffffffe) ∧
      (a.kind = 0x6ffffffe → b.file = a.file ∧
        new.sections[b.link]?.map (fun s => (s.kind,s.file)) =
          old.sections[a.link]?.map (fun s => (s.kind,s.file)) ∧
        field src ws new.format new.format.sectionTable (new.shBase j) .info = countAt old src i)

theorem NoteSurvivors.ordered (p : NoteSurvivors src ws old new n) :
    roots new (fun j => field src ws new.format new.format.sectionTable (new.shBase j) .info) =
      roots old (countAt old src) := by
  apply orderedIndexed _ _ _ _ n p.index p.size
  · simp [rootAt,p.note]
  · intro j hj
    obtain ⟨kind,rest⟩ := p.kept j hj
    by_cases h : (old.sections[if j < n then j else j+1]'(by split <;> have := p.size <;> omega)).kind = 0x6ffffffe
    · obtain ⟨area,pool,count⟩ := rest h
      have hb : new.sections[j].kind = 0x6ffffffe := kind.mpr h
      simp [rootAt,hb,h,area,pool,count]
    · have h' := mt kind.mp h
      simp [rootAt,h,h']

end CacheRoles
#print axioms CacheRoles.NoteSurvivors.ordered
