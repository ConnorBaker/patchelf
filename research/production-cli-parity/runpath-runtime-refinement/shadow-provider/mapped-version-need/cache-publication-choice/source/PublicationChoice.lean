import Patchelf.CLI.Flags
import SourceChoice
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView Patchelf.CLI
namespace VersionWord.Joint

/-- Projection of the two successful cache reads made in the original publisher. -/
def cacheChecked (src out : ByteArray) : Except String ByteArray := do
  if (src[4]? == some 1 || src[5]? == some 2) && src != out then
    let _ ← (noRuntimeCache src.size).run src
    let _ ← (noRuntimeCache out.size).run out
  return out

theorem select_cache (fallback : Unit → Except String ByteArray) (s : (noRuntimeCache src.size).run src = .ok ((),ss))
    (good : (noRuntimeCache alt.size).run alt = .ok ((),as_)) (other : fallback () = .ok alt) :
    cachePublication src raw fallback = .ok raw ∨ cachePublication src raw fallback = .ok alt := by
  by_cases changed : ((src[4]? == some 1 || src[5]? == some 2) && src != raw) = true
  · cases next : (noRuntimeCache raw.size).run raw with
    | ok _ => exact .inl (by simp [cachePublication,changed,s,next,Bind.bind,Except.bind,pure,Except.pure])
    | error e => exact .inr (by simp [cachePublication,changed,s,next,other,good,Bind.bind,Except.bind,pure,Except.pure])
  · exact .inl (by simp [cachePublication,changed,pure,Except.pure])

section
local instance : LawfulBEq ByteArray where
  rfl := by intro a; cases a with | mk x => exact beq_self_eq_true x
  eq_of_beq := by
    intro a b h
    cases a with | mk a =>
      cases b with | mk b =>
        exact congrArg ByteArray.mk (eq_of_beq (a := a) (b := b) h)

theorem selected_cache (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (source : (noRuntimeCache src.size).run src = .ok ((),ss)) (run : cachePublication src raw fallback = .ok out) :
    ∃ spans, (noRuntimeCache out.size).run out = .ok ((),spans) := by
  by_cases unchanged : src = raw
  · subst raw
    have h : cachePublication src src fallback = .ok src := by simp [cachePublication,pure,Except.pure]
    rw [h] at run
    cases run
    exact ⟨_,source⟩
  · have changed : ((src[4]? == some 1 || src[5]? == some 2) && src != raw) = true := by
      simp [foreign,unchanged]
    cases check : (noRuntimeCache raw.size).run raw with
    | ok value => cases value with
      | mk u spans =>
        cases u
        have h : cachePublication src raw fallback = .ok raw := by
          simp [cachePublication,changed,source,check,Bind.bind,Except.bind,pure,Except.pure]
        rw [h] at run
        cases run
        exact ⟨_,check⟩
    | error e =>
      cases alt : fallback () with
      | error _ =>
        have h : cachePublication src raw fallback = .error e := by
          simp [cachePublication,changed,source,check,alt,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
        rw [h] at run; cases run
      | ok dst =>
        cases result : (noRuntimeCache dst.size).run dst with
        | error _ =>
          have h : cachePublication src raw fallback = .error e := by
            simp [cachePublication,changed,source,check,alt,result,Bind.bind,Except.bind,pure,Except.pure] <;> rfl
          rw [h] at run; cases run
        | ok value => cases value with
          | mk u spans =>
            cases u
            have h : cachePublication src raw fallback = .ok dst := by
              simp [cachePublication,changed,source,check,alt,result,Bind.bind,Except.bind,pure,Except.pure]
            rw [h] at run; cases run; exact ⟨_,result⟩

end

theorem preserves_first (accepted : cacheChecked src out = .ok out) :
    cachePublication src out fallback = .ok out := by
  unfold cacheChecked at accepted
  unfold cachePublication
  by_cases test : ((src[4]? == some 1 || src[5]? == some 2) && src != out) = true
  · simp only [test,↓reduceIte] at *
    cases a : (noRuntimeCache src.size).run src with
    | error e => simp [a,Bind.bind,Except.bind] at accepted
    | ok s =>
      cases b : (noRuntimeCache out.size).run out with
      | error e => simp [a,b,Bind.bind,Except.bind] at accepted
      | ok t => simp [Bind.bind,Except.bind,pure,Except.pure]
  · simp [test,pure,Except.pure]

theorem unavailable (none : ∀ x, fallback () ≠ .ok x) :
    cachePublication src out fallback = cacheChecked src out := by
  unfold cachePublication cacheChecked
  by_cases test : ((src[4]? == some 1 || src[5]? == some 2) && src != out) = true
  · simp only [test,↓reduceIte]
    cases a : (noRuntimeCache src.size).run src with
    | error e => rfl
    | ok _ =>
      dsimp only [Bind.bind,Except.bind]
      cases b : (noRuntimeCache out.size).run out with
      | ok _ => rfl
      | error e => cases f : fallback () with
        | error x => rfl
        | ok x => exact False.elim (none _ f)
  · simp [test,pure,Except.pure,Bind.bind,Except.bind]

end VersionWord.Joint
#print axioms VersionWord.Joint.preserves_first
