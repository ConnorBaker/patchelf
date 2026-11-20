import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace Patchelf.Elf.ClassView.MappedPathSet
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for PathNameMeaning
set_option maxRecDepth 2048
attribute [local irreducible] pathNameSource retainChanged
 theorem check_observed (h : check src source text force out presentEmpty = .ok result) :
    result = out ∧ ∃ target, pathNameSource out = .ok (some target) ∧
      (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force else setMeaning source.meaning text force)) = true ∧
      (policies target == policies source) = true ∧ PathVersionNeeds.check src source out target = .ok () := by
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
      simp only [hr,checkElected,present,need,ite_true,bind,Except.bind,pure,Except.pure] at h
      by_cases hm : (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force else setMeaning source.meaning text force)) = true
      · by_cases hp : (policies target == policies source) = true
        · cases he : retainChanged src out with
          | error e => simp [hm,hp,he] at h
          | ok u =>
            cases hv : PathVersionNeeds.check src source out target with
            | error e => simp [hm,hp,he,hv] at h
            | ok v =>
              simp [hm,hp,he,hv] at h
              exact ⟨h.symm,target,rfl,hm,hp,by simpa using hv⟩
        · simp [hm,hp] at h
      · simp [hm] at h
 theorem check_sound (h : check src source text force out presentEmpty = .ok result) :
    result = out ∧ ∃ target, pathNameSource out = .ok (some target) ∧
      (normalize target.meaning == (if presentEmpty then someMeaning source.meaning text force else setMeaning source.meaning text force)) = true ∧
      (policies target == policies source) = true := by
  obtain ⟨result,target,read,meaning,policies,_⟩ := check_observed h
  exact ⟨result,target,read,meaning,policies⟩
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
    simp [check,checkElected,PathVersionNeeds.check,read,wanted,present,need,retainChanged,pure,Except.pure,bind,Except.bind]
  simp [chooseSet,checked,pure,Except.pure]
#print axioms identity_useful
end Patchelf.Elf.ClassView.MappedPathSet

namespace Patchelf.Elf.ClassView.MappedPathSet
private theorem rechecked_output
    (h : check src source text force bytes = .ok out) :
    check src source text force out = .ok out := by
  obtain rfl := (check_sound h).1
  exact h

theorem finish_rechecks (h : finish src source text force candidate recover = .ok out) :
    check src source text force out = .ok out := by
  let bytes := (cleanup src source candidate).toOption.getD candidate
  cases hc : check src source text force bytes with
  | ok result =>
    dsimp [bytes] at hc
    simp [finish,hc,pure,Except.pure] at h
    subst out
    exact rechecked_output hc
  | error first =>
    dsimp [bytes] at hc
    cases recover with
    | none => simp [finish,hc,bind,Except.bind,pure,Except.pure] at h
    | some k =>
      cases hk : k bytes with
      | error e =>
        dsimp [bytes] at hk
        simp [finish,hc,hk,bind,Except.bind,pure,Except.pure] at h
      | ok revised =>
        dsimp [bytes] at hk
        cases hv : check src source text force revised with
        | error e =>
          simp [finish,hc,hk,hv,bind,Except.bind,pure,Except.pure] at h
        | ok result =>
          simp [finish,hc,hk,hv,bind,Except.bind,pure,Except.pure] at h
          subst out
          exact rechecked_output hv

theorem finish_checked (h : finish src source text force candidate recover = .ok out) :
    (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning source.meaning text force)) :=
  (checked_meaning (finish_rechecks h)).2

private theorem checked_bind
    (h : (candidate >>= finish src source text force) = .ok out) :
    (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning source.meaning text force)) := by
  cases hc : candidate with
  | error e => simp [hc,bind,Except.bind] at h
  | ok bytes =>
    simp only [hc,bind,Except.bind] at h
    exact finish_checked h

attribute [local irreducible] stored shortened finish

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
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
/-- Source-only counted-storage identity: no future output is inspected. -/
theorem raw_identity_useful (read : pathNameSource src = .ok (some source))
    (nul : raw.data.contains 0 = true)
    (roles : (!source.linked.isEmpty || source.worlds.any (fun (_,rs) => !rs.isEmpty)) = true)
    (wanted : normalize source.meaning = someMeaning source.meaning
      (raw.extract 0 (raw.data.findIdx (· == 0))) force)
    (payload : (source.linked.all fun role => role.rows.all fun (tag,index) =>
      !pathTag tag || role.pool.extract index (index+raw.size+1) == raw.push 0) = true) :
    chooseRawSet src (some source) raw force ordinary = .ok src := by
  have present : hasRequestRole source (raw.extract 0 (raw.data.findIdx (· == 0))) = true := by
    simp only [hasRequestRole,Bool.or_assoc,roles,Bool.or_true]
  have same : check src source (raw.extract 0 (raw.data.findIdx (· == 0))) force src true = .ok src := by
    simp [check,checkElected,PathVersionNeeds.check,read,wanted,present,need,retainChanged,pure,Except.pure,bind,Except.bind]
  have rawRole : hasRequestRole source raw = true := by
    simp only [hasRequestRole,Bool.or_assoc,roles,Bool.or_true]
  have checked : checkRaw src source raw force src = .ok src := by
    simp only [checkRaw,same,bind,Except.bind,read,rawRole,retainsCounted,payload,need,ite_true,pure,Except.pure]
  simp only [chooseRawSet,nul,ite_true,rawRole,need,pure,Except.pure,bind,Except.bind,checked]
#print axioms raw_identity_useful
end Patchelf.Elf.ClassView.MappedPathSet
