import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image image Image.references Image.editReads Image.strtab Image.atPool Image.placementReads
  readings Reference retire expected held priorDetached priorFinalViews pathRetirement from Editor.Dynamic

private theorem expect_same (v f : Image) (src out : ByteArray) (refs : List Reference)
    (req : Request) (before : List Area) (active : Writes) :
    expected v f src out refs req before active =
      (priorDetached v f src out refs req before).map (fun old => (Image.atPool v old, Image.atPool f active)) := by
  unfold expected priorDetached
  simp only [List.append_assoc]
  cases h : (Image.strtab v).file.overlaps (Image.strtab f).file with
  | true => rfl
  | false =>
    cases u : Image.placementReads f out with
    | error _ => rfl
    | ok pair =>
      rcases pair with ⟨m,spans⟩
      dsimp [guard]
      simp only [Except.toOption,Option.bind]
      simp only [Image.atPool]
      split <;> split <;> simp_all

private theorem elected {b names} (h : observe b = .ok names) :
    ∃ v rs, image b = .ok v ∧ Image.references v b = .ok rs := by
  cases hv : image b with
  | error _ => simp [observe,hv,bind,Except.bind] at h
  | ok v =>
    cases hr : Image.references v b with
    | error _ => simp [observe,hv,hr,bind,Except.bind] at h
    | ok rs => exact ⟨v,rs,rfl,hr⟩

private theorem matched {v f refs again src out req before}
    (hi : image out = .ok f) (hr : Image.references f out = .ok again) :
    (priorFinalViews v src out refs req before).isSome =
    (expected v f src out refs req before (retire v src before refs req)).any
      (fun (a,b) => held out (a++b)) := by
  unfold priorFinalViews
  rw [expect_same]
  cases h : priorDetached v f src out refs req before with
  | none => simp [witness_ok hi,h,Except.toOption,Option.bind]
  | some old =>
    simp [witness_ok hi,witness_ok hr,Except.toOption,Option.bind,h,held,Image.atPool,List.all_append,List.all_map,
      Function.comp_def,guard]
    generalize (_ && _) = t
    cases t <;> rfl

theorem meaning_on_realized {src out req keep} (success : Realizes src out req) :
    PriorPathEffect src out req keep ↔ PathEffect src out req keep := by
  obtain ⟨_,start,finish⟩ := success
  obtain ⟨v,refs,hv,hr⟩ := elected start
  obtain ⟨f,again,hf,ha⟩ := elected finish
  apply or_congr_right
  by_cases k : keep = false
  case neg => simp [k]
  subst keep
  simp only [true_and]
  cases hs : Image.editReads v src refs req with
  | error msg =>
    constructor
    · simp [priorReleasedViews,hv,hr,hs,Except.toOption,Option.bind]
    · rintro ⟨v',refs',rs,_,_,a,b,c,_⟩
      cases Except.ok.inj (hv.symm.trans a)
      cases Except.ok.inj (hr.symm.trans b)
      simp [hs] at c
  | ok rs =>
    have resolved : (priorReleasedViews src out req).isSome = (priorFinalViews v src out refs req rs.2).isSome := by
      simp only [priorReleasedViews,hv,hr,hs,Except.toOption,bind,Option.bind]
      cases priorFinalViews v src out refs req rs.2 <;> rfl
    rw [resolved,matched hf ha]
    constructor
    · intro good
      exact ⟨v,refs,rs,f,_,hv,hr,hs,rfl,hf,good⟩
    · rintro ⟨v',refs',rs',f',clean,a,b,c,e,h,g⟩
      cases Except.ok.inj (hv.symm.trans a)
      cases Except.ok.inj (hr.symm.trans b)
      cases Except.ok.inj (hs.symm.trans c)
      cases Except.ok.inj (hf.symm.trans h)
      cases Except.ok.inj e
      exact g

#print axioms meaning_on_realized
#print axioms Editor.Dynamic.edit_qualification
