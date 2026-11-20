import CacheModePlan

open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded ResolutionCache.Phases
namespace CacheFitImage.TwoMode

private theorem bindOK {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem fitRead (ok : Licensed src ws []) (fresh : pathNameSource (emit src ws) = .ok (some t))
    (h : fitSource opts src text ws ok e t fresh = .ok result) :
    ∃ initial, linkedVersionSpans src ws t.view ok = .ok initial := by
  unfold fitSource at h
  repeat' first | exact ⟨_, (bindOK h).choose_spec.1⟩ | obtain ⟨_, _, h⟩ := bindOK h

def HasBodyReads (a : Ready src e) : Prop :=
  ∃ role, CacheRoles.acquireSource a = .ok role ∧
    ∃ initial, linkedVersionSpans src a.x.val role.val.view a.valid = .ok initial

private theorem stageRead (h : stageFrom force src text dest a mid parsed = .ok result) : HasBodyReads a := by
  unfold stageFrom at h
  obtain ⟨r,read,next⟩ := bindOK h
  rcases r with ⟨roles,seen,view⟩
  obtain ⟨plan,hp,_⟩ := bindOK next
  exact ⟨⟨roles,seen,view⟩,read,fitRead a.valid seen hp⟩

private theorem actionsReady (h : actionsFrom force src text pe dest files a mid parsed f phase = .ok result) :
    result.a = a := by
  unfold actionsFrom at h
  iterate 2 (obtain ⟨_,_,h⟩ := bindOK h)
  dsimp only at h
  split at h <;> first | contradiction | obtain rfl := Except.ok.inj h; rfl

private theorem actionRead (h : actionSource force producer src text pe dest files = .ok result) :
    HasBodyReads result.a := by
  unfold actionSource at h
  generalize ha : sourceReady src pe.elf = oa at h
  rcases oa with _ | a
  · contradiction
  dsimp only at h
  generalize hm : typedReadSource src a.x.val a.valid a.enough pe.elf pe.isValid a.n = om at h
  rcases om with _ | ⟨mid,parsed⟩
  · contradiction
  obtain ⟨fit,hf,rest⟩ := bindOK h
  obtain ⟨⟨step⟩,_,done⟩ := bindOK rest
  rw [actionsReady done]
  exact stageRead hf

private theorem toOK {x : Except ε α} (h : x.toOption = some a) : x = .ok a := by
  cases x <;> cases h <;> rfl

set_option maxHeartbeats 400000 in
theorem licensedBuild_reads
    (h : licensedBuild force producer src text dest files = some p) :
    (∃ roles, pathNameSource src = .ok (some roles)) ∧ HasBodyReads p.val.2.a.a := by
  unfold licensedBuild at h
  obtain ⟨⟨pe,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨roles,original⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases roles with
  | none => cases h
  | some roles =>
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    have body := actionRead (toOK ha)
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    rotate_left
    · cases h
    obtain ⟨⟨_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨⟨roles,original⟩,body⟩

theorem licensedBuild_bodyReads (h : licensedBuild force producer src text dest files = some p) :
    HasBodyReads p.val.2.a.a := (licensedBuild_reads h).2

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.licensedBuild_bodyReads
