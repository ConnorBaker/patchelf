import JointLaws
open Patchelf Elf ClassView CLI StoredNeeded
private def Included (x y : Option α) := ∀ a, x = some a → y = some a
private theorem reflInc (x : Option α) : Included x x := fun _ h => h
private theorem bindInc {x y : Option α} {f g : α → Option β}
    (i : Included x y) (j : ∀ a, Included (f a) (g a)) : Included (x >>= f) (y >>= g) := by
  intro b h
  obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a,i _ ha,j _ _ hb⟩
private theorem rawInc (h : 31 ≤ va) :
    Included (storedOffer src raw ws frame spans (Prior.windowChoice va mask key)).toOption
        (storedOffer src raw ws frame spans (windowChoice va mask key)).toOption := by
  intro a ha
  cases eq : storedOffer src raw ws frame spans (Prior.windowChoice va mask key) with
  | error _ => simp [eq,Except.toOption] at ha
  | ok b => rw [priorWritten h eq]; simpa only [eq] using ha

theorem priorAdmitted (h : 31 ≤ va)
    (hit : admittedStored? a opts src (Prior.windowChoice va mask key) = some ready) :
    admittedStored? a opts src (windowChoice va mask key) = some ready := by
  suffices inc : Included (admittedStored? a opts src (Prior.windowChoice va mask key))
      (admittedStored? a opts src (windowChoice va mask key)) from inc _ hit
  unfold admittedStored?
  with_reducible
    repeat' first
      | exact reflInc _
      | exact rawInc h
      | refine bindInc ?_ (fun _ => ?_)
      | split
#print axioms priorAdmitted
