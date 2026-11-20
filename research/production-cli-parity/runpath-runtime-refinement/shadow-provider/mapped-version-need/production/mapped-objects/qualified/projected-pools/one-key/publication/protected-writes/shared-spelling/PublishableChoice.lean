import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace VersionWord.Joint

/-- The same public choice either retains the original candidate or certifies the source-derived spelling. -/
theorem publishable {src raw alt : ByteArray} {fallback : Unit → Except String ByteArray}
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (source : (noRuntimeCache src.size).run src = .ok ((),ss))
    (good : (noRuntimeCache alt.size).run alt = .ok ((),ds)) (other : fallback () = .ok alt) :
    ∃ out, cachePublication src raw fallback = .ok out ∧ (out = raw ∨ out = alt) ∧
      ∃ spans, (noRuntimeCache out.size).run out = .ok ((),spans) := by
  cases eqv : (src == raw) with
  | true =>
    have eq : src = raw := by
      cases src with | mk a =>
        cases raw with | mk b =>
          exact congrArg ByteArray.mk (eq_of_beq (a:=a) (b:=b) eqv)
    subst raw
    exact ⟨src,by simp [cachePublication,bne,eqv,pure,Except.pure],.inl rfl,_,source⟩
  | false =>
    cases check : (noRuntimeCache raw.size).run raw with
    | ok value =>
      obtain ⟨⟨⟩,spans⟩ := value
      exact ⟨raw,by simp [cachePublication,foreign,bne,eqv,source,check,Bind.bind,Except.bind,pure,Except.pure],.inl rfl,_,check⟩
    | error reason =>
      exact ⟨alt,by simp [cachePublication,foreign,bne,eqv,source,check,other,good,Bind.bind,Except.bind,pure,Except.pure],.inr rfl,_,good⟩
end VersionWord.Joint
