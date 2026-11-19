import SelectedSuffix
import GapHeaderReadback
namespace ElfDenotation.ScheduleAudit.SelectedSuffix
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument
open ScheduleMaterialization FinalWriter WholeRootIntegration.ColumnFrame

private def observedBytes (dynamic : Bool) : List (Fin 56) :=
  [0,1,2,3] ++ if dynamic then [16,17,18,19,20,21,22,23] else []

private theorem observedOutside (dynamic : Bool) (j : Fin 56) :
    Outside (program .elf64) (columns dynamic) j.val ↔ j ∈ observedBytes dynamic := by
  trans j.val < 4 ∨ (dynamic = true ∧ 16 ≤ j.val ∧ j.val < 24)
  · have bound := j.isLt
    cases dynamic <;> simp [Outside, program, columns, wordBytes] <;> omega
  · decide +revert

def compatible? (order : ByteOrder) (h : HeaderValues .elf64) (initial : Bytes n)
    (body : List (Assignment n)) (fits : h.phoff.val+h.phnum.val*56 ≤ n) : Bool :=
  (List.finRange h.phnum.val).all fun i =>
    let dynamic := (ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i.val*56)).kind.val == 2
    (observedBytes dynamic).all fun j =>
      let k : Fin n := ⟨h.phoff.val+i.val*56+j.val, by have := i.isLt; have := j.isLt; omega⟩
      (lastWrite body k).getD (initial k) == initial k

theorem compatible?_iff : compatible? order h initial body fits = true ↔ Compatible order h initial body fits := by
  simp only [compatible?, Compatible, observedOutside, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨fun f i hi => f ⟨i,hi⟩, fun f i => f i.val i.isLt⟩
end ElfDenotation.ScheduleAudit.SelectedSuffix

namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe ScheduleAudit ScheduleMaterialization UsefulConstruction GapInsertion

/-- Pure final-writer equality on the source ELF header, before running its reader. -/
def HeaderMask (before : DirectBoundary.Boundary source) (writes : List (Assignment source.size)) : Prop :=
  ∀ i : Fin 64, (FinalWriter.lastWrite writes ⟨i.val,by
    have := source_header_fits before; have := i.isLt; omega⟩).getD (source.byte i.val) = source.byte i.val

def headerMask? (before : DirectBoundary.Boundary source) (writes : List (Assignment source.size)) : Bool :=
  (List.finRange 64).all fun i => (ScheduleAudit.FinalWriter.lastWrite writes ⟨i.val,by
    have := source_header_fits before; have := i.isLt; omega⟩).getD (source.byte i.val) == source.byte i.val

theorem headerMask?_iff : headerMask? before writes = true ↔ HeaderMask before writes := by
  simp [headerMask?,HeaderMask,List.all_eq_true]
end ElfDenotation.TypedGapInsertion
