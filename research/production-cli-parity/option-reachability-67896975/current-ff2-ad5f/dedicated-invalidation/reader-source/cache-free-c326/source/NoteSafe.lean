import NoteCongr
open Patchelf Elf ClassView
namespace CacheRemoval
private theorem safeLoop (xs : List α) (init : List β) (P : β→Prop)
    (step : α→List β→Except String (ForInStep (List β)))
    (start : ∀ a∈init,P a)
    (each : ∀ x∈xs,∀ acc, (∀ a∈acc,P a) → ∃ ys, step x acc=.ok (.yield ys) ∧ ∀ a∈ys,P a) :
    ∃ ys, forIn xs init step=.ok ys ∧ ∀ a∈ys,P a := by
  induction xs generalizing init with
  | nil => exact ⟨init,rfl,start⟩
  | cons x xs ih =>
    obtain ⟨zs,head,hz⟩ := each x (by simp) init start
    obtain ⟨ys,tail,hy⟩ := ih zs hz (fun x hx => each x (by simp [hx]))
    exact ⟨ys,by simp only [List.forIn_cons,head,bind,Except.bind]; exact tail,hy⟩
private theorem safeRange (n : Nat) (init : List β) (P : β→Prop)
    (step : Nat→List β→Except String (ForInStep (List β)))
    (start : ∀ a∈init,P a)
    (each : ∀ i<n,∀ acc, (∀ a∈acc,P a) → ∃ ys, step i acc=.ok (.yield ys) ∧ ∀ a∈ys,P a) :
    ∃ ys, forIn [:n] init step=.ok ys ∧ ∀ a∈ys,P a := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply safeLoop _ init P step start
  intro i hi
  exact each i (by simpa using hi)
private theorem reverseSafe (q : Except String (List β)) (P : β→Prop)
    (safe : ∃ ys,q=.ok ys ∧ ∀ a∈ys,P a) :
    ∃ areas,(q >>= fun ys => pure ys.reverse)=.ok areas ∧ ∀ a∈areas,P a := by
  obtain ⟨ys,eq,hy⟩ := safe
  exact ⟨ys.reverse,by rw [eq]; rfl,by intro a ha; exact hy a (List.mem_reverse.mp ha)⟩
/-- Per-original-role NOTE resources suffice to run the actual scanner. P may
be the retained source cache-note absence, transported through licensed writes. -/
theorem noteSafe (v : View) (size : Nat) (p : Nat→Slot→Nat) (worlds : List (List LoadPages))
    (P : RuntimeNoteArea→Prop)
    (each : ∀ i<v.segments.size,p i .kind=4 → ∃ origins,
      worlds.mapM (fun ls => match pageOrigin ls ⟨p i .address,p i .memorySize⟩ with
        | some o => Except.ok o | _ => Except.error "mapped NOTE lacks a complete file origin")=.ok origins ∧
      ∀ o∈origins.eraseDups,
        (Span.mk o (p i .memorySize)).within size ∧
        P ⟨i,⟨o,p i .memorySize⟩,max 4 (p i .alignment),origins.eraseDups.length==1⟩) :
    ∃ areas, noteAreasIn v size p worlds=.ok areas ∧ ∀ a∈areas,P a := by
  unfold noteAreasIn
  apply reverseSafe
  apply safeRange _ [] P _ (by simp)
  intro i hi acc good
  dsimp only
  split
  · exact ⟨acc,rfl,good⟩
  · rename_i eligible
    have kind : p i .kind=4 := by
      have h := Bool.eq_false_iff.mpr eligible
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h
      exact h.1
    split
    · exact ⟨acc,rfl,good⟩
    · split
      · obtain ⟨origins,originEq,bounds⟩ := each i hi kind
        simp only [pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
        erw [originEq]
        dsimp only [bind,Except.bind]
        obtain ⟨ys,loop,hy⟩ := safeLoop origins.eraseDups acc P (fun o before => do
          need ((Span.mk o (p i .memorySize)).within size) "mapped NOTE file origin outside the file"
          pure (.yield (⟨i,⟨o,p i .memorySize⟩,max 4 (p i .alignment),origins.eraseDups.length==1⟩::before))) good (by
          intro o ho before hb
          have bound := bounds o ho
          exact ⟨⟨i,⟨o,p i .memorySize⟩,max 4 (p i .alignment),origins.eraseDups.length==1⟩::before,
            by simp [need,bound.1,pure,Except.pure,bind,Except.bind],by intro a ha; rcases List.mem_cons.mp ha with e|h; exact e ▸ bound.2; exact hb a h⟩)
        exact ⟨ys,by erw [loop],hy⟩
      · exact ⟨acc,rfl,good⟩
end CacheRemoval
#print axioms CacheRemoval.noteSafe
