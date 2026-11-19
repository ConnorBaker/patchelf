import RowsWireFirst
namespace ElfDenotation.GapProgramAction.Bridge
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDefinitionProbe
open GapInsertion SharedDocument UsefulConstruction

abbrev laneSource (source : Buffer) (base : Nat) (q : Nat) (k : Fin 8) :=
  source.byte (base+8*q+k.val)
abbrev addresses (base : Nat) (writes : List (Nat × Nat)) :=
  writes.map (fun p => (base+8*p.1,p.2))

theorem source_column (b : DirectBoundary.Boundary source) (i : Nat) (hi : i < b.image.programs.length)
    (c : Fin 6) (k : Fin 8) :
    laneSource source b.image.header.phoff.val (7*i+(c.val+1)) k =
      (scalar b.image.order 8).symm (wordColumn b.image.programs[i] c) k := by
  rw [← wire_column]
  have h := ProgramTableMeaning.wire_of_runtime_table (source_row_stages b).1 b.programsRead i hi
    ⟨8*(c.val+1)+k.val,by have := c.isLt; have := k.isLt; omega⟩
  apply Eq.trans _ h.symm
  unfold laneSource
  congr 1
  dsimp
  omega

theorem scalar_column (b : DirectBoundary.Boundary source) (writes : List (Nat × Nat))
    (i : Nat) (hi : i < b.image.programs.length) (c : Fin 6) :
    wordColumn ((scalarProgramRows source b.image.order b.image.header
      (addresses b.image.header.phoff.val writes))[i]'(by
        simp only [scalarProgramRows,List.length_map,List.length_range,source_program_count b]; exact hi)) c =
      scalar b.image.order 8 (writeLanes b.image.order writes
        (laneSource source b.image.header.phoff.val) (7*i+(c.val+1))) := by
  simp only [scalarProgramRows,List.getElem_map,List.getElem_range]
  refine (interpret_column b.image.order _ c).trans ?_
  apply congrArg (scalar b.image.order 8)
  funext k
  apply Eq.trans _ (scalarOverlay_lanes _ _ _ _ _ _)
  apply congrArg (scalarOverlay _ _ _)
  dsimp
  omega

theorem source_first (b : DirectBoundary.Boundary source) (i : Nat) (hi : i < b.image.programs.length)
    (flags : Bool) : firstColumn b.image.programs[i] flags =
    scalar b.image.order 4 (fun k => source.byte (b.image.header.phoff.val+i*56+
      ((if flags then 4 else 0)+k.val))) := by
  have eq := interpret_first b.image.order ((programInterpret ⟨.elf64,b.image.order⟩).symm b.image.programs[i]) flags
  rw [Equiv.apply_symm_apply] at eq
  rw [eq]
  apply congrArg (scalar b.image.order 4)
  funext k
  exact ProgramTableMeaning.wire_of_runtime_table (source_row_stages b).1 b.programsRead i hi _

theorem scalar_first (b : DirectBoundary.Boundary source) (writes : List (Nat × Nat))
    (i : Nat) (hi : i < b.image.programs.length) (flags : Bool)
    (miss : ∀ entry ∈ writes, 7*i ≠ entry.1) :
    firstColumn ((scalarProgramRows source b.image.order b.image.header
      (addresses b.image.header.phoff.val writes))[i]'(by
        simp only [scalarProgramRows,List.length_map,List.length_range,source_program_count b]; exact hi)) flags =
      firstColumn b.image.programs[i] flags := by
  simp only [scalarProgramRows,List.getElem_map,List.getElem_range,source_first b]
  refine (interpret_first b.image.order _ flags).trans ?_
  apply congrArg (scalar b.image.order 4)
  funext k
  let j : Fin 8 := ⟨(if flags then 4 else 0)+k.val,by cases flags <;> have := k.isLt <;> simp <;> omega⟩
  have eq := scalarOverlay_lanes b.image.order b.image.header.phoff.val writes source.byte (7*i) j
  rw [writeLanes_miss _ _ _ _ miss] at eq
  simpa only [show 8*(7*i)=i*56 by omega,j] using eq

theorem program_ext {p t : Program} (kind : firstColumn p false = firstColumn t false)
    (flags : firstColumn p true = firstColumn t true) (cols : ∀ c, wordColumn p c = wordColumn t c) :
    p = t := by
  cases p; cases t
  congr
  all_goals first | exact cols 0 | exact cols 1 | exact cols 2 | exact cols 3 | exact cols 4 | exact cols 5
end ElfDenotation.GapProgramAction.Bridge
