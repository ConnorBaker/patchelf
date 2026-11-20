import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView

private theorem guard_ok (p : Prop) [Decidable p] {x : Except String α} {why : String}
    (h : (if p then x else .error why) = .ok val) : p ∧ x = .ok val := by
  split at h <;> simp_all

/-- The successful reader exposes the exact header cells that chose its section table. -/
theorem section_header_selection {hdr : ByteArray} {size : Nat} {p s}
    (ok : viewTables hdr size p s = .ok v) :
    identify hdr = .ok v.format ∧
    v.format.field hdr v.format.header 0 .shentsize = v.format.sectionTable.size ∧
    v.sht = ⟨v.format.field hdr v.format.header 0 .shoff,
      v.format.field hdr v.format.header 0 .shnum * v.format.sectionTable.size⟩ := by
  unfold viewTables at ok
  cases id : identify hdr with
  | error why => simp only [id,bind,Except.bind] at ok; contradiction
  | ok f =>
    simp only [id,bind,Except.bind,pure,Except.pure] at ok
    iterate 5 obtain ⟨_,ok⟩ := guard_ok _ ok
    obtain ⟨stride,ok⟩ := guard_ok _ ok
    iterate 2 obtain ⟨_,ok⟩ := guard_ok _ ok
    iterate 3 (split at ok <;> try contradiction)
    cases ok
    simp [eq_of_beq stride]

end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.section_header_selection
