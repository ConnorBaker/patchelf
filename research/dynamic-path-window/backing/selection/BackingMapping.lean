import BackingPlan

namespace ElfDenotation.BackingMapping
open NameOnly.RuntimeCore SharedLoadGeometry Growth.FormatSpec IsolatedLoad

/-- Source-computed program list for the actual movedProgramOffset writes.
Modulo is the emitted ELF64 word interpretation; GoodOffsets rules it out for
successful actual placement. Virtual geometry and kind are unchanged. -/
def programs (rows : List Program) (w : Program) (sink : Nat) : List Program :=
  rows.map fun row => match movedProgramOffset w row sink with
    | none => row
    | some dest => {row with offset := ⟨dest % (256^8),Nat.mod_lt _ (by decide)⟩}

private theorem source_selected (programs : List Program) (load : Program)
    (member : load ∈ programs) (contains : candidate address width load = true)
    (observed : mapped (segments programs) address width = .ok oldOffset) :
    programs.filter (candidate address width) = [load] := by
  rw [mapped_offsets] at observed
  unfold mappingOffsets at observed
  generalize selected : programs.filter (candidate address width) = rows at observed
  cases rows with
  | nil => simp [uniqueOffset] at observed
  | cons row tail =>
    cases tail with
    | nil =>
      have inside : load ∈ [row] := by
        rw [← selected]
        exact List.mem_filter.mpr ⟨member,contains⟩
      have same : load = row := by simpa using inside
      exact congrArg (fun p => [p]) same.symm
    | cons next rest => simp [uniqueOffset] at observed

/-- Rebase the complete source-computed list, including other program headers
whose physical extents share the writable LOAD. All competing LOADs remain
noncandidates by actual SOURCE uniqueness, irrespective of changed offsets. -/
theorem mapped_programs (rows : List Program) (w : Program) (sink : Nat)
    (member : w ∈ rows) (load : w.kind.val = 1)
    (lower : w.address.val ≤ address) (upper : address + width ≤ w.address.val + w.fileSize.val)
    (observed : mapped (segments rows) address width = .ok oldOffset)
    (sinkFits : sink < 256^8) :
    mapped (segments (programs rows w sink)) address width =
      .ok (sink + (address - w.address.val)) := by
  have contains : candidate address width w = true := by simp [candidate,load,lower,upper]
  have selected := source_selected rows w member contains observed
  let update := fun row : Program => match movedProgramOffset w row sink with
    | none => row
    | some dest => {row with offset := ⟨dest % (256^8),Nat.mod_lt _ (by decide)⟩}
  have invariant (row : Program) : candidate address width (update row) =
      candidate address width row := by
    dsimp [update]
    cases movedProgramOffset w row sink <;> rfl
  have filtering : (rows.map update).filter (candidate address width) =
      (rows.filter (candidate address width)).map update := by
    simp only [List.filter_map, Function.comp_def, invariant]
  rw [mapped_offsets]
  unfold mappingOffsets programs
  change uniqueOffset (((rows.map update).filter (candidate address width)).map
    (fun row => row.offset.val + (address - row.address.val))) = _
  rw [filtering, selected]
  simp [update, movedProgramOffset, uniqueOffset, Nat.mod_eq_of_lt sinkFits]

end ElfDenotation.BackingMapping
