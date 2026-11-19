import ColumnFrame
import SourceWire
namespace ElfDenotation.SectionTableFrame
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore UsefulConstruction
open WholeRootIntegration.ColumnFrame
/-- Byte framing is reflected by the SAME schema interpretation, including duplicate labels. -/
theorem interpret_frame (order : ByteOrder) (schema : Schema) (allowed : Nat → Bool)
    (old fresh : Fin (rowSize schema) → UInt8)
    (same : ∀ i, Outside schema allowed i.val → fresh i = old i) :
    Agree schema allowed (Schema.interpret order schema old) (Schema.interpret order schema fresh) := by
  induction schema generalizing allowed with
  | nil => trivial
  | cons field rest ih =>
    rcases field with ⟨slot,width⟩
    constructor
    · intro no
      rw [Schema.interpret_head,Schema.interpret_head]
      apply congrArg (scalar order width)
      funext i
      symm
      apply same
      exact ⟨fun _ => no,fun outside => by
        change width ≤ i.val at outside
        exact False.elim (Nat.not_le_of_lt i.isLt outside)⟩
    · rw [Schema.interpret_tail,Schema.interpret_tail]
      apply ih
      intro i outside
      apply same
      refine ⟨?_,?_⟩
      · intro impossible
        change width+i.val < width at impossible
        omega
      · intro _
        simpa only [Nat.add_sub_cancel_left] using outside

def row (file : Buffer) (order : ByteOrder) (offset : Nat) : SectionVersions.Section :=
  Schema.interpret order (sectionTable .elf64) (fun i => file.byte (offset+i.val))

theorem read_row (fits : offset+64 ≤ file.size) :
    ((Schema.readRow order (sectionTable .elf64) offset).run file).value = .ok (row file order offset) := by
  have bound : (⟨offset⟩ : Span (rowSize (sectionTable .elf64))).Fits file := fits
  simp only [Schema.readRow,GrowRead.value_bind_def,GrowRead.readSpan,bound,↓reduceIte,
    Bind.bind,Except.bind,GrowRead.value_pure_instance,row]

theorem read_table_of_growth (observed : SectionVersions.readSections source order h = .ok old)
    (growth : source.size ≤ target.size) :
    SectionVersions.readSections target order h = .ok ((List.range h.shnum.val).map
      (fun i => row target order (h.shoff.val+i*64))) := by
  unfold SectionVersions.readSections ElfDenotation.require at observed ⊢
  split at observed
  next good =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
    have fits : h.shoff.val+h.shnum.val*64 ≤ target.size := by omega
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,good,fits,and_self,
      ↓reduceIte,Bind.bind,Except.bind]
    apply List.mapM_eq_ok_iff_forall₂.mpr
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp,?_⟩
    intro i hi hj
    simp only [List.get_eq_getElem,List.getElem_range,List.getElem_map]
    apply read_row
    simp only [List.length_range] at hi
    omega
  next rejected => cases observed
end ElfDenotation.SectionTableFrame
