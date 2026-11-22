module
public import Patchelf.CLI.PathOccurrences
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI.PathOccurrences
namespace OccurrenceOrder
attribute [local instance] byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning

theorem residual {src raw : ByteArray} {s : PathNameSource} {force : Bool}
    (out : Checked src s raw force) (hm : multiple s = true) (hn : raw.data.contains 0 = false) :
    (Patchelf.CLI.PathOccurrences.check src s raw force out.val).isOk =
    (goal src s raw force).toOption.any (setMeaning s.meaning raw force == ·) := by
  obtain ⟨out,t,read,accepted⟩ := out
  cases hr : hasRequestRole s raw <;> cases he : (normalize t.meaning == setMeaning s.meaning raw force) <;>
    cases hp : (policies t == policies s) <;> cases hc : retainChanged src out <;>
    simp [acceptElected, hr, he, hp, hc, need, bind, Except.bind, pure, Except.pure] at accepted
  rename_i u
  cases u
  have eq := eq_of_beq he
  have counted : checkCounted src s t raw force = .ok () := by simp only [checkCounted, hn]; rfl
  cases hg : goal src s raw force with
  | error => simp only [Patchelf.CLI.PathOccurrences.check, read, hm, bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, counted, hg]; rfl
  | ok value =>
    cases h : (setMeaning s.meaning raw force == value) <;>
      simp only [Patchelf.CLI.PathOccurrences.check, read, hm, counted, hg, bind, Except.bind, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, eq, h, hp, hc, accepted, need, pure, Except.pure,
        Except.isOk, Except.toOption, Option.any_some] <;> rfl
end OccurrenceOrder
