import Patchelf.Elf.PackageObjectReads
open Patchelf.Elf.ClassView
namespace SelectRoster

private def maps (f : α → β) (a : Except String α) (b : Except String β) :=
  ∀ x, a = .ok x → b = .ok (f x)
private def liftStep (f : α → β) : ForInStep α → ForInStep β
  | .yield x => .yield (f x)
  | .done x => .done (f x)

private theorem loop (xs : List ι) (f : α → β)
    (g : ι → α → Except String (ForInStep α)) (k : ι → β → Except String (ForInStep β))
    (step : ∀ i s, maps (liftStep f) (g i s) (k i (f s))) (s : α) :
    maps f (forIn xs s g) (forIn xs (f s) k) := by
  induction xs generalizing s with
  | nil => intro x h; simpa using congrArg (fun z => Except.map f z) h
  | cons i xs ih =>
    simp only [List.forIn_cons]
    intro x h
    cases e : g i s with
    | error _ => simp [e,bind,Except.bind] at h
    | ok y =>
      have h' := step i s y e
      cases y with
      | done y =>
        have eq : y = x := by simpa [e,bind,Except.bind,pure,Except.pure] using h
        subst x
        simp [h',liftStep,bind,Except.bind,pure,Except.pure]
      | yield y => simpa [h',liftStep,bind,Except.bind] using ih y x (by simpa [e,bind,Except.bind] using h)

private def selected (ids : List ObjectId) (r : ObjectLocation) := ids.contains (r.table,r.symbol)

private theorem rows (ids : List ObjectId) (whole v src limit ro t n sym acc) :
    maps (List.filter (selected ids))
      (objectRowsAt whole v src limit ro t n sym acc)
      (objectRowsAt whole v src limit ro t n sym (acc.filter (selected ids)) (fun j => !ids.contains (t,j))) := by
  unfold objectRowsAt
  simp only [bind_pure,Std.Legacy.Range.forIn_eq_forIn_range']
  apply loop
  intro j s x h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases yes : ids.contains (t,j) = true
  all_goals
    by_cases bad : sym j .link = 65535 <;>
      simp [*,bind,Except.bind,need,pure,Except.pure,throw] at h ⊢
  all_goals
    repeat' first
      | (split at h <;> simp_all)
      | (subst x; simp_all [liftStep])

  all_goals
    cases e : v.sections[sym j .link]? with
    | none => simp_all
    | some owner =>
      by_cases room : ((owner.addr ≤ sym j .value ∧ sym j .value + sym j .fileSize ≤ owner.addr + owner.file.len ∨
          ((whole = true ∧ owner.kind = 7) ∧ owner.file.len = sym j .fileSize) ∧ sym j .info < 16) ∧
          sym j .value + sym j .fileSize ≤ limit)
      all_goals simp_all [Nat.not_le_of_lt]
      all_goals
        by_cases alloc : v.format.field src v.format.sectionTable (v.shBase (sym j .link)) .flags &&& 2 = 0 <;>
          by_cases writable : ro = true ∧ v.format.field src v.format.sectionTable (v.shBase (sym j .link)) .flags % 2 = 1 <;>
          simp_all
      all_goals subst x; simp_all [selected,liftStep]
theorem roster (ids : List ObjectId) (v src old) (h : objectLocations v src = .ok old) :
    objectLocationsWith v src (2^32) false (fun t j => !ids.contains (t,j)) = .ok (old.filter (selected ids)) := by
  unfold objectLocations objectLocationsWith objectLocationsAt at h
  unfold objectLocationsWith objectLocationsAt
  simp only [bind_pure,← Array.forIn_toList] at h ⊢
  apply loop _ (List.filter (selected ids)) _ _ _ [] old h
  intro ⟨tab,i⟩ s x ok
  dsimp only at ok ⊢
  split at ok <;> rename_i kind
  · simp [kind,pure,Except.pure] at ok ⊢
    subst x; rfl
  · simp only [kind,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok ⊢
    split at ok
    · contradiction
    · rename_i e
      split at ok
      · contradiction
      · rename_i full result
        rw [rows ids _ _ _ _ _ _ _ _ _ _ result]
        cases ok
        rfl

theorem selected_find (ids : List ObjectId) (i : ObjectId) (mem : i ∈ ids) (os : List ObjectLocation) :
    (os.filter (selected ids)).find? (fun o => (o.table,o.symbol)==i) =
    os.find? (fun o => (o.table,o.symbol)==i) := by
  rw [List.find?_filter]
  congr 1
  funext o
  by_cases eq : (o.table,o.symbol)=i <;> simp [selected,eq,mem]

end SelectRoster
