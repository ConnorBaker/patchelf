import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace Patchelf.Research.Fitting

/-- The cleanup fallback returns its supplied file for every target when the
    original roles already exclude cleanup. This includes failed target reads. -/
theorem ordinary_cleanup (src out : ByteArray) (before : PathNameSource)
    (skip : MappedPathSet.supported before = false ∨ MappedPathSet.bounded before = false) :
    (MappedPathSet.cleanup src before out).toOption.getD out = out := by
  unfold MappedPathSet.cleanup
  cases h : pathNameSource out with
  | error => rfl
  | ok target =>
    cases target with
    | none => rfl
    | some t =>
      rcases skip with h | h <;> simp only [h,Bool.false_and,Bool.and_false,Bool.not_false,
        bind,Except.bind,pure,Except.pure,ite_true,Except.toOption,Option.getD]

end Patchelf.Research.Fitting
#print axioms Patchelf.Research.Fitting.ordinary_cleanup
