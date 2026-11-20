import Patchelf.CLI.Flags
namespace Patchelf.Research.StopStep
open Patchelf.Elf Patchelf.CLI
private theorem eqb {x y : ByteArray} : (x == y) = true ↔ x = y := by
  cases x with | mk a =>
    cases y with | mk b =>
      change (a == b) = true ↔ ByteArray.mk a = ByteArray.mk b
      simp

theorem lifted (src dst : ByteArray) (before after : ParsedElf)
    (orig : parse src = .ok before) (parsed : parse dst = .ok after)
    (reads : pathProgramReads src before.elf = #[])
    (retained : ClassView.retainRuntimeRelocations src dst = .ok ()) :
    (ProgramEditSource.ofInput src before).step dst true =
      .ok ⟨dst,after,#[],none⟩ := by
  have ofInput : ProgramEditSource.ofInput src before = ⟨src,before,#[],none⟩ := by
    simp only [ProgramEditSource.ofInput, reads]
  rw [ofInput]
  by_cases same : dst = src
  · subst dst
    rw [orig] at parsed
    cases parsed
    unfold ProgramEditSource.step
    simp only [eqb.mpr (rfl : src = src), Option.isNone_none, Bool.and_self, ↓reduceIte]
    rfl
  · have diff : (dst == src) = false := Bool.eq_false_iff.mpr (fun h => same (eqb.mp h))
    have restore (usable : Bool) (storage : String) :
        restorePathProgramReadsIn #[] after.elf dst usable storage = .ok dst := rfl
    unfold ProgramEditSource.step
    simp only [diff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, parsed, Except.mapError,
      Option.isNone_none, Bool.true_or, eqb.mpr (rfl : dst = dst), restore, retained,
      bind, Except.bind,pure,Except.pure]
end Patchelf.Research.StopStep
