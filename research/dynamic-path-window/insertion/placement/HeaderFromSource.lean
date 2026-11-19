import ClaimedOverlay
import GapHeaderReadback

namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore UsefulConstruction

/-- Exact source-side equality on the bytes a caller elects. The ordered writes
may overlap; this checks the resulting byte at the source position. -/
def keepsBytes (source : Buffer) (order : ByteOrder) (fields : List (Nat × Nat))
    (off width : Nat) : Bool :=
  (List.range width).all fun j => scalarOverlay order fields source.byte (off+j) == source.byte (off+j)

theorem header_from_claimed (before : DirectBoundary.Boundary source)
    (sameSize : target.size = source.size)
    (frame : ∀ i, i < source.size → claimedFileByte before.image i →
      target.byte i = scalarOverlay before.image.order fields source.byte i)
    (kept : keepsBytes source before.image.order fields 0 64 = true) :
    runtimeHeader target = .ok (before.image.order,before.image.header) := by
  have bound := source_header_fits before
  apply runtimeHeader_of_bytes before sameSize bound
  intro j
  have old := List.all_eq_true.mp kept j.val (List.mem_range.mpr j.isLt)
  rw [frame _ (by have := j.isLt; omega) (Or.inl j.isLt)]
  simpa using old

theorem construct_source_selectors
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let fields := sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps
    keepsBytes source before.image.order fields 0 64 = true →
    (List.range before.image.header.phnum.val).all (fun i =>
      keepsBytes source before.image.order fields (before.image.header.phoff.val+i*56) 8) = true →
    ∃ target rows, constructWithReuse reuse source before mode path = .ok target ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok rows ∧
      rows.map (fun p => (p.kind,p.flags)) = before.image.programs.map (fun p => (p.kind,p.flags)) := by
  intro fields header selectors
  obtain ⟨target,built,sameSize,frame⟩ := construct_claimed_overlay c
  have sourceRead := before.programsRead
  have sourceTable := ProgramTableMeaning.runtime_table (source_row_stages before).1
  have count := congrArg List.length (Except.ok.inj (sourceRead.symm.trans sourceTable))
  simp only [List.length_map,List.length_range] at count
  have upto := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  obtain ⟨rows,read⟩ := selectors_of_header before (header_from_claimed before sameSize frame header)
    (fun i hi j => by
      have ir := List.mem_range.mp hi
      have jr := j.isLt
      rw [frame _ (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩))]
      have yes := List.all_eq_true.mp selectors i hi
      simpa using List.all_eq_true.mp yes j.val (List.mem_range.mpr j.isLt))
  exact ⟨target,rows,built,read⟩

end ElfDenotation.GapInsertion
