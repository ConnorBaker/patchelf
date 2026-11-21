import Narrow
import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI OrderedAdd
namespace AcceptedAdd

private theorem project (seen : fixedRefs v src ls q=.ok refs) :
    fixedRefs v src ls q (· == 1)=.ok (refs.filter (·.1==1)) := by
  unfold fixedRefs at seen ⊢
  cases h : v.activeRuntimeRows src q.pos q.len (some ls) <;> simp only [h,bind,Except.bind] at seen ⊢
  · contradiction
  rename_i rows
  cases p : v.mappedPool src ls rows <;> simp only [p] at seen ⊢
  · contradiction
  exact OrderedAdd.AnchorRows.justNeeded _ _ seen

private theorem selectedAnchor (a : Anchor) (hv : view src=.ok v) (hl : v.i386Pages src=some ls)
    (hd : (v.section src ".dynamic").map (fun d => (d.addr,d.file.len))=.ok (va,sz))
    (read : fixedRefs v src ls ⟨va,sz⟩ (· == 1)=.ok ns) (ha : sourceAnchor src=some a) :
    a.table=⟨va,sz⟩ ∧ a.names=ns := by
  cases h : v.section src ".dynamic" with
  | error e => rw [h] at hd; cases hd
  | ok d =>
    rw [h] at hd; cases hd
    unfold sourceAnchor at ha
    simp only [hv,Except.toOption,bind,Option.bind_eq_some_iff,Option.some.injEq,exists_eq_left'] at ha
    obtain ⟨_,_,ls',layers,d',sectE,_,_,_,_,ns',names,_,_,_,_,last⟩ := ha
    rw [hl] at layers
    cases layers
    rw [h] at sectE
    cases sectE
    rw [read] at names
    cases names
    cases last
    exact ⟨rfl,rfl⟩

theorem registered (w : Witness src name out (some choice)) (h : sourceAnchor src=some a) :
    a.check out [name]=.ok out := by
  obtain ⟨rows,hr⟩ := Option.isSome_iff_exists.mp (by simpa using w.anchored)
  obtain ⟨sz,refs,decl,_,before,after,_⟩ := w.fixed rows hr
  obtain ⟨table,names⟩ := selectedAnchor a w.oldView w.originalMapping decl (project before) h
  have eq : (added name refs).filter (·.1==1)=added name (refs.filter (·.1==1)) := by
    simp [added,addedDynamicStrings,nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,Array.filter_append]
  have new := (project after).trans (congrArg Except.ok eq)
  simp [Anchor.check,w.newView,w.newMapping,table,names,new,added,need,bind,Except.bind,pure,Except.pure]
end AcceptedAdd
namespace AcceptedAdd
private theorem fromBind {m : Except String α} {k : α → Except String β}
    (h : m >>= k = .ok b) : ∃ a, m=.ok a ∧ k a=.ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a,rfl,h⟩

private theorem layoutRegistered (h : checkedAddLayout src name page compact (some choice)=.ok out)
    (ha : sourceAnchor src=some a) : a.check out [name]=.ok out := by
  unfold checkedAddLayout at h
  obtain ⟨p,_,h⟩ := fromBind h
  obtain ⟨_,_,h⟩ := fromBind h
  obtain ⟨_,_,h⟩ := fromBind h
  obtain ⟨_,_,h⟩ := fromBind h
  obtain ⟨_,_,h⟩ := fromBind h
  obtain ⟨_,_,h⟩ := fromBind h
  cases h
  exact registered (Classical.choice p.effect) ha

private theorem checkedValue (a : Anchor) (h : a.check input names=.ok out) : input=out := by
  unfold Anchor.check at h
  obtain ⟨v,_,h⟩ := fromBind h
  split at h
  · obtain ⟨_,_,h⟩ := fromBind h
    obtain ⟨_,_,h⟩ := fromBind h
    cases h; rfl
  · cases h

theorem registeredWinner (ha : sourceAnchor src = some a)
    (success : addForeign src replaced names page keep true=.ok out) : a.check out names=.ok out := by
  unfold addForeign at success
  simp only [ite_true,ha,Option.map_some] at success
  split at success
  next why old =>
    split at success
    next n ns =>
      have one : nameSet [n]=[n] := by simp [nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
      have norm : addedDynamicStrings names = addedDynamicStrings [n] := by
        funext refs; simp only [addedDynamicStrings,ns,one]
      have checkSame : a.check out names = a.check out [n] := by simp only [Anchor.check,norm]
      rw [checkSame]
      cases result : addBeforeDynamic src n page (some .first) with
      | error e => simp [result,Except.mapError] at success
      | ok b =>
        simp only [result,Except.mapError,Except.ok.injEq] at success
        subst out
        unfold addBeforeDynamic at result
        split at result
        next _ first => cases result; exact layoutRegistered first ha
        next _ _ => exact layoutRegistered result ha
    next => contradiction
  next b prior =>
    cases success
    obtain ⟨old,_,check⟩ := fromBind prior
    have same := checkedValue a check
    subst out
    exact check
end AcceptedAdd
#print axioms AcceptedAdd.registeredWinner
