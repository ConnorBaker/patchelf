import TypedSelectedAddress
namespace ElfDenotation.ScheduleAudit.SelectedSuffix
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument
open ScheduleMaterialization FinalWriter WholeRootIntegration.ColumnFrame

private def outsideDecidable (schema : Schema) (mask : Nat → Bool) (index : Nat) : Decidable (Outside schema mask index) := by
  cases schema with
  | nil => exact isTrue trivial
  | cons field rest =>
    letI := outsideDecidable rest (fun i => mask (i+1)) (index-field.2)
    change Decidable ((index < field.2 → mask 0 = false) ∧
      (field.2 ≤ index → Outside rest (fun i => mask (i+1)) (index-field.2)))
    infer_instance

private instance (mask : Nat → Bool) (index : Nat) : Decidable (Outside (program .elf64) mask index) :=
  outsideDecidable _ _ _

def compatible? (order : ByteOrder) (h : HeaderValues .elf64) (initial : Bytes n)
    (body : List (Assignment n)) (fits : h.phoff.val+h.phnum.val*56 ≤ n) : Bool :=
  (List.finRange h.phnum.val).all fun i => (List.finRange 56).all fun j =>
    if Outside (program .elf64)
      (columns ((ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i.val*56)).kind.val == 2)) j.val then
      (lastWrite body ⟨h.phoff.val+i.val*56+j.val,by have := i.isLt; have := j.isLt; omega⟩).getD
        (initial ⟨h.phoff.val+i.val*56+j.val,by have := i.isLt; have := j.isLt; omega⟩) ==
        initial ⟨h.phoff.val+i.val*56+j.val,by have := i.isLt; have := j.isLt; omega⟩
    else true

theorem compatible?_iff : compatible? order h initial body fits = true ↔ Compatible order h initial body fits := by
  simp only [compatible?,Compatible,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro all i hi j outside
    simpa only [outside,↓reduceIte,beq_iff_eq] using all ⟨i,hi⟩ j
  · intro all i j
    split
    · next outside => exact beq_iff_eq.mpr (all i.val i.isLt j outside)
    · rfl
end ElfDenotation.ScheduleAudit.SelectedSuffix

namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe ScheduleAudit ScheduleMaterialization UsefulConstruction GapInsertion

def headerMask? (before : DirectBoundary.Boundary source) (writes : List (Assignment source.size)) : Bool :=
  (List.finRange 64).all fun i => (ScheduleAudit.FinalWriter.lastWrite writes ⟨i.val,by
    have := source_header_fits before; have := i.isLt; omega⟩).getD (source.byte i.val) == source.byte i.val

theorem headerMask?_iff : headerMask? before writes = true ↔ HeaderMask before writes := by
  simp [headerMask?,HeaderMask,List.all_eq_true]
end ElfDenotation.TypedGapInsertion
