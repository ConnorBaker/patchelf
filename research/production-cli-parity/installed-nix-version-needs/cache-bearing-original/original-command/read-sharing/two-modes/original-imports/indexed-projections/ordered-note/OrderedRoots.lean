import Std

theorem orderedNone {α : Type} (xs ys : List (Option α)) (n : Nat)
    (hn : n < xs.length) (size : ys.length + 1 = xs.length)
    (gone : xs[n] = none)
    (survives : ∀ j (hj : j < ys.length), ys[j] =
      xs[if j < n then j else j+1]'(by split <;> omega)) :
    ys.filterMap id = xs.filterMap id := by
  have h : ys = xs.eraseIdx n := by
    apply List.ext_getElem (by rw [List.length_eraseIdx_of_lt hn]; omega)
    intro j hy hx
    rw [survives j hy, List.getElem_eraseIdx hx]
    split <;> simp_all
  rw [h, List.eraseIdx_eq_take_drop_succ, List.filterMap_append]
  have decomp := congrArg (List.filterMap (id : Option α → Option α)) (List.take_append_drop n xs)
  rw [List.filterMap_append, List.drop_eq_getElem_cons hn] at decomp
  simpa [gone] using decomp
#print axioms orderedNone
theorem orderedIndexed {α β γ : Type} (old : Array α) (new : Array β)
    (f : α × Nat → Option γ) (g : β × Nat → Option γ) (n : Nat)
    (hn : n < old.size) (size : new.size + 1 = old.size)
    (gone : f (old[n],n) = none)
    (kept : ∀ j (hj : j < new.size), let i := if j < n then j else j+1
      g (new[j],j) = f (old[i]'(by change (if j < n then j else j+1) < old.size; split <;> omega),i)) :
    new.zipIdx.toList.filterMap g = old.zipIdx.toList.filterMap f := by
  apply Eq.trans _ (show (old.zipIdx.toList.map f).filterMap id = _ by simp [List.filterMap_map])
  rw [show new.zipIdx.toList.filterMap g = (new.zipIdx.toList.map g).filterMap id by simp [List.filterMap_map]]
  refine orderedNone _ _ n (by simpa using hn) (by simpa using size) (by simpa using gone) ?_
  intro j hj
  simpa using kept j (by simpa using hj)
#print axioms orderedIndexed
