import CacheRoom

namespace Patchelf.Research.NeededPublic
open CLI Elf
abbrev cacheState (b : ByteArray) (p : ParsedElf) : FlagFileState := ⟨⟨b,p,#[],none⟩,none⟩

private theorem same (b : ByteArray) : (b == b) = true := by
  cases b with | mk a => change (a == a) = true; simp
private theorem pureIO {α β : Type} (a : α) (f : α → IO β) :
    (pure a >>= f : IO β) = f a := rfl

/-- The actual cache stage on an input with no retained program reads. The
potential post-drop parse error remains in the computed result. -/
theorem cache_stage (src : ByteArray) (pe : ParsedElf)
    (parsed : parse src = .ok pe) (bytes : ByteArray) (ix : Nat → Except String Nat)
    (produced : ResolutionCache.removeWithProgramMap src pe.elf = .ok (bytes,ix)) :
    flagDropResolutionCache.run (cacheState src pe) = (do
      let target ← IO.ofExcept ((parse bytes).mapError (fun e => (CliError.parseFailed e).message))
      return ((),cacheState bytes target)) := by
  by_cases h : bytes = src
  · subst bytes
    simp [flagDropResolutionCache, produced, flagStep, parsed, same, pureIO, IO.ofExcept, Except.mapError]
  · have different : (bytes == src) = false := by
      cases bytes with | mk a => cases src with | mk b =>
        change (a == b) = false
        exact beq_eq_false_iff_ne.mpr (fun eq => h (congrArg ByteArray.mk eq))
    have mode : (OldSections.Edit.other == OldSections.Edit.path) = false := rfl
    have step : (cacheState src pe).toProgramEditSource.step bytes false (some ix) none =
        ((parse bytes).mapError .parseFailed).map (fun t => (cacheState bytes t).toProgramEditSource) := by
      cases ht : parse bytes <;>
        simp [ProgramEditSource.step, different, ht, restorePathProgramReadsIn, Except.mapError,
          pure, Except.pure, Bind.bind, Except.bind, same, Functor.map, Except.map]
    cases ht : parse bytes <;>
      simp [flagDropResolutionCache, produced, flagStep, different, mode, step, ht, IO.ofExcept,
        Except.mapError, Except.map, pureIO]
    rfl

/-- Source resources produce the actual cache bytes and expose exactly the
parser continuation of the public state transition, including its errors. -/
theorem CacheRoom.flag_drop {pe : ParsedElf} (h : CacheRoom src pe.elf i note) (parsed : parse src = .ok pe)
    (empty : pathProgramReads src pe.elf = #[]) :
    ∃ bytes ix, ResolutionCache.removeWithProgramMap src pe.elf = .ok (bytes,ix) ∧
      flagDropResolutionCache.run ⟨ProgramEditSource.ofInput src pe,none⟩ = (do
        let target ← IO.ofExcept ((parse bytes).mapError (fun e => (CliError.parseFailed e).message))
        return ((),cacheState bytes target)) := by
  obtain ⟨⟨bs,ix⟩,run⟩ := h.drops
  have init : FlagFileState.mk (ProgramEditSource.ofInput src pe) none = cacheState src pe := by
    simp [ProgramEditSource.ofInput,empty,cacheState]
  exact ⟨bs,ix,run,init ▸ cache_stage src pe parsed bs ix run⟩

end Patchelf.Research.NeededPublic
