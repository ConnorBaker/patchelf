import Before
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded
set_option maxHeartbeats 2000000
private theorem marked_error (h : (x : Except String α) = .error e) : marked x = .error e := by cases h; rfl


theorem checkStop_original : Before.checkStop src r ss reading copy = checkStop src r ss reading copy := by
  by_cases h : Licensed src (r.stopWords src copy) (r.stopFrame ss) <;>
    cases p : prefix? src (r.stopWords src copy) (r.stopFrame ss) r.head (r.rows.filter DynamicRows.retained) <;>
    simp only [Before.checkStop,checkStop,checkRemoved,h,p,dif_pos,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

theorem compact_original : Before.removalPlan src = removalPlan src := by
  unfold Before.removalPlan
  split
  · rename_i err h; simp only [removalPlan,marked_error h,Bind.bind,Except.bind]; rfl
  · rename_i r ss reading
    split
    · rename_i err h
      simp only [removalPlan,marked_success reading,compactAt,marked_error h,Bind.bind,Except.bind]; rfl
    · rename_i ws assigned
      by_cases h : Licensed src ws (r.removalFrame ss) <;>
        cases p : prefix? src ws (r.removalFrame ss) r.head (r.rows.filter DynamicRows.retained) <;>
        simp only [removalPlan,marked_success reading,compactAt,marked_success assigned,checkRemoved,h,p,dif_pos,Bind.bind,Except.bind,Pure.pure,Except.pure] <;> rfl

theorem plan_original : Before.stopPlan src = stopPlan src := by
  unfold Before.stopPlan
  split
  · rename_i err h; simp only [stopPlan,marked_error h,Bind.bind,Except.bind]; rfl
  · rename_i r ss reading
    simp only [stopPlan,marked_success reading,Bind.bind,Except.bind,chooseStop,checkStop_original]
    cases checkStop src r ss reading true <;> rfl

attribute [local irreducible] read Header.rows StoredRunpath.header chooseStop checkStop prefix? compactAt
theorem stop_original : Before.removeStop src = removeStop src := by
  suffices ∀ x, read src = x → Before.removeStop src = removeStop src from this _ rfl
  intro x
  cases x with
  | error err =>
    intro h
    simp only [Before.removeStop,removeStop,h,marked_error h,Bind.bind,Except.bind]
  | ok pair =>
    obtain ⟨r,ss⟩ := pair
    intro h
    simp only [Before.removeStop,removeStop,marked_success h,h,Bind.bind,Except.bind,stopAt]
    by_cases absent : r.rows.all DynamicRows.retained
    · simp only [absent,ite_true]; rfl
    · simp only [absent]
      rw [plan_original,stopPlan,marked_success h]
      simp only [Bind.bind,Except.bind]
      cases chooseStop src ⟨(r,ss),h⟩ <;> rfl
theorem preferred_original : Before.removePreferred src = removePreferred src := by
  rw [removePreferred_eq]
  unfold Before.removePreferred
  rw [stop_original]
  cases removeStop src with
  | ok _ => rfl
  | error _ =>
    change (Before.removalPlan src >>= _) = (removalPlan src >>= _)
    rw [compact_original]

#print axioms preferred_original
#print axioms compact_original
end Patchelf.Elf.ClassView.StoredRunpath
