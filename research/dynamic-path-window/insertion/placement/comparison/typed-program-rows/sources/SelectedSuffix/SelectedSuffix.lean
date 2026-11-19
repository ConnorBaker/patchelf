import StdFinalWriter
import ProgramTableMeaning
import SectionTableFrame
namespace ElfDenotation.ScheduleAudit.SelectedSuffix
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument
open ScheduleMaterialization FinalWriter WholeRootIntegration.ColumnFrame

/-- Only kind and, for DYNAMIC, address are observed by this elected-address query. -/
def columns (dynamic : Bool) (i : Nat) : Bool := !(i == 0 || dynamic && i == 3)

def Compatible (order : ByteOrder) (h : HeaderValues .elf64) (initial : Bytes n)
    (body : List (Assignment n)) (fits : h.phoff.val+h.phnum.val*56 ≤ n) : Prop :=
  ∀ i (hi : i < h.phnum.val) (j : Fin 56),
    Outside (program .elf64)
      (columns ((ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)).kind.val == 2)) j.val →
    (lastWrite body ⟨h.phoff.val+i*56+j.val,by omega⟩).getD
      (initial ⟨h.phoff.val+i*56+j.val,by omega⟩) = initial ⟨h.phoff.val+i*56+j.val,by omega⟩

private theorem address_of_agree (old fresh : Schema.Values (program .elf64)) (mask : Nat → Bool)
    (fields : Agree (program .elf64) mask old fresh) (allowed : mask 3 = false) :
    ((programValuesEquiv .elf64) fresh).address = ((programValuesEquiv .elf64) old).address :=
  (fields.2.2.2.1 allowed).symm

theorem row_fields (order : ByteOrder) (h : HeaderValues .elf64) (initial : Bytes n)
    (body : List (Assignment n)) (fits : h.phoff.val+h.phnum.val*56 ≤ n)
    (compatible : Compatible order h initial body fits) (i : Nat) (hi : i < h.phnum.val) :
    let old := ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)
    let fresh := ProgramTableMeaning.row (eagerBuffer body initial) order (h.phoff.val+i*56)
    fresh.kind = old.kind ∧ (old.kind.val = 2 → fresh.address = old.address) := by
  dsimp only
  have fields := SectionTableFrame.interpret_frame order (program .elf64)
    (columns ((ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)).kind.val == 2))
    (fun j => (⟨n,initial⟩ : Buffer).byte (h.phoff.val+i*56+j.val))
    (fun j => (eagerBuffer body initial).byte (h.phoff.val+i*56+j.val)) (by
      intro j outside
      have point := compatible i hi j outside
      rw [eagerBuffer_eq]
      have bound : h.phoff.val+i*56+j.val < n := by
        have hj : j.val < 56 := j.isLt
        omega
      simpa only [Buffer.byte,apply_last,dite_eq_left bound] using point)
  refine ⟨(fields.1 (by simp [columns])).symm,?_⟩
  intro dynamic
  have allowed : columns ((ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)).kind.val == 2) 3 = false := by
    unfold columns
    rw [dynamic]
    rfl
  simpa only [ProgramTableMeaning.row,programInterpret,Equiv.trans_apply] using address_of_agree _ _ _ fields allowed

/-- Actual final readPrograms and its actual DYNAMIC election, for the SAME source-selected header.
No other Program columns, including GNU_STACK p_paddr, need be preserved. -/
theorem selected_address (order : ByteOrder) (h : HeaderValues .elf64) (initial : Bytes n)
    (body : List (Assignment n)) (fits : h.phoff.val+h.phnum.val*56 ≤ n)
    (compatible : Compatible order h initial body fits)
    (old : List Program) (prefixRead : readPrograms ⟨n,initial⟩ order h = .ok old)
    (selected : (old.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) = [address]) :
    ∃ actual, readPrograms (eagerBuffer body initial) order h = .ok actual ∧
      (actual.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) = [address] := by
  let actual := (List.range h.phnum.val).map fun i =>
    ProgramTableMeaning.row (eagerBuffer body initial) order (h.phoff.val+i*56)
  refine ⟨actual,ProgramTableMeaning.read_table _ order h (by simpa [eagerBuffer_eq] using fits),?_⟩
  have oldRows := ProgramTableMeaning.read_table (⟨n,initial⟩ : Buffer) order h fits
  rw [prefixRead] at oldRows
  have oldEq := Except.ok.inj oldRows
  rw [oldEq] at selected
  have paired : List.Forall₂ (fun (a b : Program) => b.kind = a.kind ∧
      (a.kind.val = 2 → b.address = a.address))
      ((List.range h.phnum.val).map fun i => ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)) actual := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [actual],?_⟩
    intro i hi hj
    simp only [List.get_eq_getElem,actual,List.getElem_map,List.getElem_range]
    exact row_fields order h initial body fits compatible i (by simpa using hi)
  have filtered := List.rel_filter (R := fun (a b : Program) => b.kind = a.kind ∧
    (a.kind.val = 2 → b.address = a.address))
    (p := fun a => a.kind.val == 2) (q := fun b => b.kind.val == 2)
    (by intro a b relation; simp only [relation.1]) paired
  have same : (actual.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) =
      (((List.range h.phnum.val).map fun i => ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)).filter
        (fun p => p.kind.val == 2)).map (fun p => p.address.val) := by
    apply List.ext_getElem
    · simpa using filtered.length_eq.symm
    · intro i hi hj
      simp only [List.length_map] at hi hj
      have rel := (List.forall₂_iff_get.mp filtered).2 i hj hi
      have member := List.getElem_mem (l := ((List.range h.phnum.val).map fun i =>
        ProgramTableMeaning.row ⟨n,initial⟩ order (h.phoff.val+i*56)).filter (fun p => p.kind.val == 2)) hj
      have kind := (List.mem_filter.mp member).2
      simp only [beq_iff_eq] at kind
      simpa only [List.getElem_map,List.get_eq_getElem] using congrArg (fun x : Word .elf64 => x.val) (rel.2 kind)
  exact same.trans selected
end ElfDenotation.ScheduleAudit.SelectedSuffix
