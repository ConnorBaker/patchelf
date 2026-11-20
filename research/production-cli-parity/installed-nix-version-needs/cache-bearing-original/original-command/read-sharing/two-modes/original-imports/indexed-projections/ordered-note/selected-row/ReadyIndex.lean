import ReadyRow
import ViewSectionRows
open Patchelf.Elf Reader ClassView StoredNeeded Patchelf.Research.TypedTables
namespace Patchelf.Elf.ResolutionCache.Phases

/-- The actual selected section's decoded link and source-projected count at the compacted ordinal. -/
theorem Ready.verneedIndex (pe : ParsedElf) (a : Ready src pe.elf) (parsed : parse src = .ok pe)
    (held : Licensed src a.x.val [⟨40,8⟩]) (fmt : a.v.format = le64)
    (i : Nat) (inside : i < pe.elf.sections.size) (kept : i ≠ a.n) :
    let row := src.extract (a.g.sh+i*64) (a.g.sh+(i+1)*64)
    let j := if i < a.n then i else i-1
    readU32 row 4 = 0x6ffffffe →
    (readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < a.n) →
    (readU32 row 40).toNat ≠ a.n →
    ∃ (hn : a.n < pe.elf.sections.size) (hj : j < a.v.sections.size),
      Projection.field src a.x.val a.v.format a.v.format.sectionTable (a.v.shBase j) .info = (readU32 row 44).toNat ∧
      (pe.elf.sections.eraseIdx a.n hn)[a.v.sections[j].link]? = pe.elf.sections[(readU32 row 40).toNat]? := by
  intro row j kind count link
  obtain ⟨viewed,tab,hn,b,bytes,info,refer⟩ := a.verneedRow pe parsed held fmt i inside kept kind count link
  have sz := viewTables_section_count viewed
  have entire := (section_header_selection viewed).2.2
  rw [fmt] at entire sz
  have cap := congrArg Span.len (entire.symm.trans tab)
  change le64.field (emit src a.x.val) le64.header 0 .shnum * 64 = (pe.elf.sections.size-1)*64 at cap
  have hj : j < a.v.sections.size := by dsimp [j]; split <;> omega
  have atRow := viewTables_section_at viewed ⟨j,hj⟩
  have origin : a.v.shBase j = a.g.sh+j*64 := by rw [View.shBase,tab,fmt]; rfl
  have bound := (geometrySection src pe.elf a.n a.rt a.geometryRead).2.1
  have fit : a.v.shBase j+64 ≤ (emit src a.x.val).size := by rw [origin,emit_size]; dsimp [j]; split <;> omega
  have field32 (k : Nat) (hk : k+4 ≤ 64) :
      le64.read (emit src a.x.val) (a.v.shBase j+k) 4 = (readU32 b k).toNat := by
    have same := (Span.mk (a.v.shBase j) 64).read_bytes _ fit le64 k 4 hk
    rw [bytes,read32] at same
    exact same.symm
  refine ⟨hn,hj,?_,?_⟩
  · rw [← Projection.field_eq a.valid,fmt]
    change le64.read _ (_+44) 4 = _
    rw [field32 44 (by decide),info]
  · have loc := congrArg ClassView.Section.link atRow
    simp only [compactSection,fmt] at loc
    change a.v.sections[j].link = le64.read _ (_+40) 4 at loc
    rw [loc,field32 40 (by decide)]
    exact refer
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.Ready.verneedIndex
