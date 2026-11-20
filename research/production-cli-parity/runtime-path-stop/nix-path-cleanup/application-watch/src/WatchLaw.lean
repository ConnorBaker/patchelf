import WatchChoice

namespace Patchelf.Research.Apps
open Elf Elf.ClassView MappedPathSet
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 2048
attribute [local irreducible] choose accept pathNameSource readWatch

theorem emitted {src out : ByteArray}
    (ran : set src qs text force ordinary = .ok out) :
    ∃ source before, pathNameSource src = .ok (some source) ∧ readWatch src qs = .ok before ∧
      readWatch out qs = .ok before ∧
      (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning source.meaning text force)) := by
  unfold set at ran
  cases raw : text.data.contains 0
  case true =>
    have gate : need (!text.data.contains 0) "counted text with embedded NUL requires a separate storage contract" = .error "counted text with embedded NUL requires a separate storage contract" := by rw [raw]; rfl
    simp only [gate,bind,Except.bind,reduceCtorEq] at ran
  case false =>
    have gate : need (!text.data.contains 0) "counted text with embedded NUL requires a separate storage contract" = .ok () := by rw [raw]; rfl
    simp only [gate,bind,Except.bind,pure,Except.pure] at ran
    cases hs : pathNameSource src with
    | error e => simp [hs] at ran
    | ok source =>
      cases source with
      | none => simp [hs] at ran
      | some s =>
        cases reading : readWatch src qs with
        | error e => simp [hs,reading] at ran
        | ok before =>
          simp only [hs,reading] at ran
          cases chosen : choose src qs before s text force ordinary with
          | error e => simp [chosen] at ran
          | ok result =>
            have same : result.bytes = out := by simpa [chosen] using ran
            subst out
            exact ⟨s,before,rfl,rfl,result.application,result.path⟩

theorem identity_useful {src text : ByteArray}
    (raw : text.data.contains 0 = false)
    (hs : pathNameSource src = .ok (some source)) (read : readWatch src qs = .ok before)
    (wanted : normalize source.meaning = setMeaning source.meaning text force)
    (present : hasRequestRole source text = true) : set src qs text force ordinary = .ok src := by
  have checked : check src source text force src = .ok src := by
    simp [check,hs,wanted,present,need,retainChanged,pure,Except.pure,bind,Except.bind]
  obtain ⟨effect,e⟩ := checked_meaning checked
  let out : Result qs before source text force := ⟨src,read,e⟩
  have accepted : accept src qs before source text force src = .ok out := by
    unfold accept
    split
    next he => simp [checked] at he
    next eq =>
      cases checked.symm.trans eq
      split
      next he => simp [read] at he
      next obs =>
        cases read.symm.trans obs
        simp [out]
  have gate : need (!text.data.contains 0) "counted text with embedded NUL requires a separate storage contract" = .ok () := by rw [raw]; rfl
  simp only [set,gate,hs,read,choose,accepted,bind,Except.bind,pure,Except.pure]
  rfl
end Patchelf.Research.Apps
#print axioms Patchelf.Research.Apps.emitted
#print axioms Patchelf.Research.Apps.identity_useful

theorem Patchelf.Research.Apps.empty_watch (src : ByteArray) : readWatch src [] = .ok [] := rfl
