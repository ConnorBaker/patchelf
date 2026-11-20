import VersionStepCorrection
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet
namespace CacheFitImage
set_option linter.unusedSimpArgs false

theorem stepFrom_present (has : r.rows.any (·.1 == 0x6ffffff0) = true) :
    stepFromNew src ws v r acc = stepFrom src ws v r acc := by
  unfold stepFromNew stepFrom
  simp only [has, dite_true]
  cases he : recordsFrom src ws v r with
  | error _ => rfl
  | ok e =>
    rcases e with ⟨entries,seen⟩
    cases hv : marked (dynamicValue r.rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM") with
    | error _ => simp [bind,Except.bind,hv]
    | ok value =>
      rcases value with ⟨va,found⟩
      cases hr : CacheRoles.sharedRead src ws v v r.layers r.layers va
        ((r.symbols.foldl (fun m syms => max m syms.size) 0)*2) with
      | error _ => simp [bind,Except.bind,hv,hr]
      | ok right =>
        rcases right with ⟨bytes,orig,fresh⟩
        simp only [bind,Except.bind,hv,hr,pure,Except.pure]
        split <;> rename_i x _
        · rfl
        · rcases x with ⟨x,hx⟩; cases x <;> rfl

private theorem emptyTag {r : PathNameRole} {k : Nat} (noTag : r.rows.any (·.1 == k) = false) :
    r.rows.filter (·.1 == k) = #[] := Array.filter_eq_empty_iff.mpr (Array.any_eq_false'.mp noTag)

theorem stepFrom_prior {src ws v} {r : PathNameRole} {acc out} (h : stepFrom src ws v r acc = .ok out) :
    stepFromNew src ws v r acc = .ok out := by
  cases has : r.rows.any (·.1 == 0x6ffffff0) with
  | true => rwa [stepFrom_present has]
  | false =>
    unfold stepFrom at h
    have key : dynamicValue r.rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM" = .error "expected one ambiguous VERSYM" := by
      unfold dynamicValue; rw [emptyTag has]; rfl
    have failed {α : Type} {x : Except String α} {msg} (err : x = .error msg) : marked x = .error msg := by subst x; rfl
    cases q : recordsFrom src ws v r <;> simp only [q,failed key,bind,Except.bind,reduceCtorEq] at h

theorem absent_success {src ws v} {r : PathNameRole} {acc : List Span}
    (noNeed : r.rows.any (·.1 == 0x6ffffffe) = false)
    (noVersym : r.rows.any (·.1 == 0x6ffffff0) = false) :
    ∃ out, stepFromNew src ws v r acc = .ok out ∧ out.val = acc := by
  have plain : versionStep src.size (fun ls => v.runtimeOrigin (some ls) src)
      (fun ls => v.runtimeBytes (some ls) src) (fun _ => .ok []) r acc = .ok (.yield acc) := by
    unfold versionStep
    simp only [bind,Except.bind,List.isEmpty_nil,Bool.not_true, Bool.false_eq_true,
      if_false,pure,Except.pure,noVersym]
    rfl
  have recovered {α : Type} {x : Except String α} {a} (h : x = .ok a) : marked x = .ok ⟨a,h⟩ := by subst x; rfl
  unfold stepFromNew
  simp only [recordsFrom,emptyTag noNeed,dite_true,pure,Except.pure,bind,Except.bind,noVersym,Bool.false_eq_true,dite_false,recovered plain]
  exact ⟨_,rfl,rfl⟩
end CacheFitImage
#print axioms CacheFitImage.stepFrom_prior
#print axioms CacheFitImage.absent_success
