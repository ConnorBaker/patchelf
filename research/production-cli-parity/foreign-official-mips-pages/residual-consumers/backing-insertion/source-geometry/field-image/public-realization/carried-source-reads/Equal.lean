import PublicFile
import HistoryPublicFile
open Patchelf Elf ClassView Fields Fields.Columns
set_option linter.unusedSimpArgs false
namespace Patchelf.Research.Growth
private theorem mapBind {r : Except String α} {k : α → Except String β} {h : α → Except String γ}
    {f : β → γ} (step : ∀ a, (k a).map f = h a) : (r >>= k).map f = r >>= h := by
  cases r with | error => rfl | ok a => exact step a

private theorem seenOk {r : Except String α} (h : r=.ok x) :
    observe r=.ok ⟨x,h⟩ := by subst r; rfl

private theorem retained_eq (o : Origins) (src b raw : ByteArray) (refs : Array Ref)
    (layout : SourceLayout o b raw refs page) (early : Outer.Source o.v src raw) :
    (retainedAfterScrub o src b raw refs layout early).map (fun p => PLift.up p.down.2) =
      History.retainedAfterScrub o src b raw refs layout early := by
  unfold retainedAfterScrub History.retainedAfterScrub
  repeat' (apply mapBind; first | rintro ⟨_,_⟩ | rintro ⟨_⟩)
  rfl

private theorem ready_eq (src raw : ByteArray) (pg : Nat) :
    (ready src raw pg).map Subtype.val = History.ready src raw pg := by
  unfold ready History.ready
  repeat' (apply mapBind; first | rintro ⟨_,_⟩ | rintro ⟨_⟩ | intro a)
  all_goals rw [← retained_eq]
  all_goals cases retainedAfterScrub _ _ _ _ _ _ _ <;> rfl

private theorem roles_eq (x : WithRefs src raw pg) :
    (originalRoles x).map (fun p => PLift.up p.down.2) = History.originalRoles x.val := by
  unfold originalRoles History.originalRoles
  simp only [seenOk x.property]
  repeat' (apply mapBind; first | rintro ⟨_,_⟩ | rintro ⟨_⟩)
  rfl

private def former (q : Qualified src raw pg) : History.Qualified src raw pg :=
  ⟨q.toReady,q.mappedRoles,q.objects,q.versions,q.relocs⟩

private theorem others_eq (x : Ready src raw pg) (facts) :
    (qualifyOthers x facts).map former = History.qualifyOthers x facts.2 := by
  unfold qualifyOthers History.qualifyOthers
  repeat' (apply mapBind; intro a)
  rfl

private theorem realize_eq (q : Qualified src raw pg) :
    (realize q).val=(History.realize (former q)).val := by
  have h := (realize q).property.1
  unfold History.realize former
  split
  · rename_i fail
    change q.choice.plan.emit=Except.error _ at fail
    rw [h] at fail; cases fail
  · rename_i yes
    exact Except.ok.inj (h.symm.trans yes)

private theorem seenError {r : Except String α} (h : r=.error e) :
    observe r=.error e := by subst r; rfl

private theorem qualify_eq (src raw : ByteArray) (pg : Nat) :
    (qualifyPublic src raw pg).map former = History.qualifyPublic src raw pg := by
  unfold qualifyPublic History.qualifyPublic
  rw [←ready_eq]
  cases ready src raw pg with
  | error => rfl
  | ok x =>
    simp only [Except.map,bind,Except.bind]
    have h := roles_eq x
    cases h' : originalRoles x with
    | error err => simp [h',Except.map] at h; rw [←h]
    | ok facts =>
      simp only [h',Except.map] at h
      rw [←h]
      exact others_eq x.val facts.down

theorem path_eq (src raw : ByteArray) (pg : Nat) :
    pathFromSource src raw pg = History.pathFromSource src raw pg := by
  unfold pathFromSource History.pathFromSource
  rw [←qualify_eq]
  cases qualifyPublic src raw pg with
  | error => rfl
  | ok q =>
    apply congrArg Except.ok
    apply congrArg (fun (o : {b // Realizes q.toReady b}) =>
      (⟨q.toReady,o⟩ : (x : Ready src raw pg) × {b // Realizes x b}))
    exact Subtype.ext (realize_eq q)

theorem file_eq (src raw : ByteArray) (pg : Nat) :
    verifiedFile src raw pg = History.verifiedFile src raw pg := by
  unfold verifiedFile History.verifiedFile qualifyPublic
  rw [←ready_eq]
  cases hx : ready src raw pg with
  | error err => rfl
  | ok x =>
    simp only [Except.map,bind,Except.bind]
    have roles := roles_eq x
    cases hm : originalRoles x with
    | error err => simp [hm,Except.map] at roles; simp only [seenError roles.symm,Except.bind]; rfl
    | ok facts =>
      simp only [hm,Except.map] at roles
      have others := others_eq x.val facts.down
      cases hq : qualifyOthers x.val facts.down with
      | error err => simp [hq,Except.map] at others; simp only [seenOk roles.symm,seenError others.symm,Except.bind,hq]; rfl
      | ok q =>
        simp only [hq,Except.map] at others
        simp only [seenOk roles.symm,seenOk others.symm,Except.bind,hq,pure,Except.pure]
        apply congrArg Except.ok
        apply Subtype.ext
        exact realize_eq q
end Patchelf.Research.Growth

#print axioms Patchelf.Research.Growth.file_eq
#print axioms Patchelf.Research.Growth.path_eq
