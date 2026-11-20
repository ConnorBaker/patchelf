import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace Patchelf.Elf.ClassView.MappedPathSet
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning
set_option maxRecDepth 2048
attribute [local irreducible] pathNameSource retainChanged
 theorem check_sound (h : check src source text force out presentEmpty = .ok result) :
    result = out ∧ ∃ target, pathNameSource out = .ok (some target) ∧
      (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force else setMeaning source.meaning text force)) = true ∧
      (policies target == policies source) = true := by
  unfold check at h
  have present : hasRequestRole source text = true := by
    cases value : hasRequestRole source text with
    | false => simp [need,value,bind,Except.bind] at h
    | true => rfl
  simp only [need,present,ite_true,pure,Except.pure,bind,Except.bind] at h
  cases hr : pathNameSource out with
  | error e => simp [hr] at h
  | ok target =>
    cases target with
    | none => simp [hr] at h
    | some target =>
      by_cases hm : (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force else setMeaning source.meaning text force)) = true
      · by_cases hp : (policies target == policies source) = true
        · cases he : retainChanged src out with
          | error e => simp [hr,hm,hp,he] at h
          | ok u =>
            simp [hr,hm,hp,he] at h
            exact ⟨h.symm,target,rfl,hm,hp⟩
        · simp [hr,hm,hp] at h
      · simp [hr,hm] at h
theorem checked_meaning (h : check src source text force out = .ok result) :
    result = out ∧ (Option.map normalize <$> pathNameRoles out) =
      .ok (some (setMeaning source.meaning text force)) := by
  obtain ⟨same,target,read,meaning,_⟩ := check_sound h
  refine ⟨same,?_⟩
  simp only [pathNameRoles,read,Functor.map,Except.map,Option.map]
  exact congrArg (fun m => Except.ok (some m)) (eq_of_beq meaning)
#print axioms checked_meaning
end Patchelf.Elf.ClassView.MappedPathSet
namespace Patchelf.Elf.ClassView.MappedPathSet
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Actual source acquisition plus the already satisfied phase request gives
success and complete byte identity, without a future file/check premise. -/
theorem identity_useful (read : pathNameSource src = .ok (some source))
    (wanted : normalize source.meaning = setMeaning source.meaning text force)
    (present : hasRequestRole source text = true) :
    chooseSet src (some source) text force ordinary = .ok src := by
  have checked : check src source text force src = .ok src := by
    simp [check,read,wanted,present,need,retainChanged,pure,Except.pure,bind,Except.bind]
  simp [chooseSet,checked,pure,Except.pure]
#print axioms identity_useful
end Patchelf.Elf.ClassView.MappedPathSet

namespace Patchelf.Elf.ClassView.MappedPathSet
private theorem checked_bind
    (h : (candidate >>= finish src source text force) = .ok out) :
    (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning source.meaning text force)) := by
  cases hc : candidate with
  | error e => simp [hc,bind,Except.bind] at h
  | ok bytes =>
    simp only [hc,bind,Except.bind,finish] at h
    obtain ⟨same,effect⟩ := checked_meaning h
    simpa only [← same] using effect

attribute [local irreducible] stored shortened check finish

theorem chooseSet_sound (h : chooseSet src (some source) text force ordinary = .ok out) :
    (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning source.meaning text force)) := by
  cases hi : check src source text force src with
  | ok same =>
    simp only [chooseSet,hi,pure,Except.pure] at h
    have equal : same = out := Except.ok.inj h
    subst out
    obtain ⟨sameSrc,effect⟩ := checked_meaning hi
    rw [sameSrc]
    exact effect
  | error e =>
    cases ho : (ordinary >>= finish src source text force) with
    | ok chosen =>
      simp only [chooseSet,hi,ho,pure,Except.pure] at h
      obtain rfl := Except.ok.inj h
      exact checked_bind ho
    | error bad =>
      cases hs : (stored src source (if force then 15 else 29) text >>= finish src source text force) with
      | ok chosen =>
        simp only [chooseSet,hi,hs,ho,pure,Except.pure] at h
        obtain rfl := Except.ok.inj h
        exact checked_bind hs
      | error why =>
        simp only [chooseSet,hi,hs,ho] at h
        exact checked_bind h
#print axioms chooseSet_sound
end Patchelf.Elf.ClassView.MappedPathSet
