import Dispatch
namespace Patchelf.Research.ProductionRemoval
open Elf CLI

/-- A sufficient source profile: every nonempty independent program payload
lies outside the named dynamic pool's file interval. -/
def NoPoolReaders (e : ElfFile) : Prop :=
  ∀ pool, e.dynstrIdx.bind (e.sections[·]?) = some pool → ∀ i (hi : i<e.phdrs.size),
    hasProgramPayload e.phdrs[i] = true →
    e.phdrs[i].offset.val+e.phdrs[i].filesz.val ≤ pool.offset.val ∨
      pool.offset.val+pool.encodedSize ≤ e.phdrs[i].offset.val

theorem reads_empty (h : NoPoolReaders e) : pathProgramReads bs e = #[] := by
  unfold pathProgramReads
  cases hp : e.dynstrIdx.bind (e.sections[·]?) with
  | none => rfl
  | some pool =>
    have skip (i : Nat) (hi : i<e.phdrs.size) :
        (hasProgramPayload e.phdrs[i] &&
          decide (e.phdrs[i].offset.val < pool.offset.val+pool.encodedSize) &&
          decide (pool.offset.val < e.phdrs[i].offset.val+e.phdrs[i].filesz.val)) = false := by
      by_cases pay : hasProgramPayload e.phdrs[i] = true
      · rcases h pool hp i hi pay with l|r
        · simp [Nat.not_lt_of_ge l]
        · simp [Nat.not_lt_of_ge r]
      · simp [pay]
    simp only [skip, Bool.false_eq_true, if_false]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    have idFold {α β : Type} (l : List α) (x : β) : l.foldl (fun y _ => y) x = x := by
      induction l <;> simp_all
    simp [idFold]

theorem restored (h : NoPoolReaders e) (dst : ElfFile) (out : ByteArray) (required : Bool) :
    restorePathProgramReadsIn (pathProgramReads src e) dst out required = .ok out := by
  rw [reads_empty h]
  rfl

/-- On a fresh CLI state with no overlapping program reader, the entire
changed-byte post-write step reduces to a single actual production parse.
Both parse failure and success are preserved. -/
theorem step_eq_parse (src out : ByteArray) (pe : ParsedElf) (h : NoPoolReaders pe.elf)
    (changed : (out == src) = false) :
    (ProgramEditSource.ofInput src pe).step out true =
      ((parse out).mapError CliError.parseFailed).map
        (fun target => (⟨out,target,#[],none⟩ : ProgramEditSource)) := by
  have same (b : ByteArray) : (b == b) = true := by
    cases b with | mk data => change (data == data) = true; simp
  have empty (dst) (require : Bool) : restorePathProgramReadsIn #[] dst out require = .ok out := rfl
  cases result : parse out <;>
    simp [ProgramEditSource.ofInput, ProgramEditSource.step, changed, reads_empty h,
      result, empty, same, Except.mapError, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

abbrev initialState (src : ByteArray) (pe : ParsedElf) : FlagFileState :=
  ⟨ProgramEditSource.ofInput src pe,none⟩

theorem flagStep_parse_only (src out : ByteArray) (pe : ParsedElf) (h : NoPoolReaders pe.elf) :
    (flagStep (.ok (.bytes out)) .path).run (initialState src pe) =
      (if out == src then pure ((),initialState src pe) else do
        let target ← IO.ofExcept ((parse out).mapError (fun err => (CliError.parseFailed err).message))
        pure ((),⟨⟨out,target,#[],none⟩,none⟩)) := by
  have pb {α β : Type} (a : α) (f : α → IO β) : (pure a >>= f : IO β) = f a := rfl
  cases same : (out == src) with
  | true => simp [flagStep, initialState, ProgramEditSource.ofInput, same, pb]
  | false =>
    have reduced := step_eq_parse src out pe h same
    cases parsed : parse out <;>
      simp [flagStep, initialState, show (ProgramEditSource.ofInput src pe).bytes = src from rfl,
        show (OldSections.Edit.path == OldSections.Edit.path) = true from rfl, same, pb, reduced, parsed, IO.ofExcept, Except.map, Except.mapError]
    all_goals rfl

#print axioms NoPoolReaders
#print axioms reads_empty
#print axioms restored
#print axioms step_eq_parse
#print axioms initialState
#print axioms flagStep_parse_only

end Patchelf.Research.ProductionRemoval
