import RuntimeStopProof
import GeneratedPrefix
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath

theorem planAt_useful (reading : read src = .ok r)
    (license : Licensed src (r.words src) (r.frame src)) :
    ∃ p, planAt src r reading = .ok p := by
  have eq := plan_output r reading (read_parts reading).2.1
  cases actual : planAt src r reading with
  | ok p => exact ⟨p,rfl⟩
  | error e => simp only [actual,Except.map,if_pos license] at eq; cases eq

theorem remove_at (reading : read src = .ok r) :
    remove src = if r.rows.all DynamicRows.retained then .ok src
      else (planAt src r reading).map Plan.output := by
  unfold remove
  split
  · rename_i e bad
    rw [reading] at bad
    cases bad
  · rename_i found good
    have same : found = r := Except.ok.inj (good.symm.trans reading)
    subst found
    split
    · rfl
    · cases planAt src r reading <;> rfl

def result (src : ByteArray) (r : Read) : ByteArray :=
  if r.rows.all DynamicRows.retained then src else emit src (r.words src)

/-- Original numeric reading and byte ownership imply actual success and
fresh emitted interpretation. No future reader/check success is a premise. -/
theorem remove_useful (reading : read src = .ok r)
    (admission : r.rows.all DynamicRows.retained = true ∨
      Licensed src (r.words src) (r.frame src)) :
    remove src = .ok (result src r) ∧
    read (result src r) = .ok {r with rows := r.rows.filter DynamicRows.retained} := by
  by_cases absent : r.rows.all DynamicRows.retained = true
  · have same : r.rows.filter DynamicRows.retained = r.rows :=
      List.filter_eq_self.mpr (List.all_eq_true.mp absent)
    constructor
    · rw [remove_at reading,if_pos absent]
      simp only [result,if_pos absent]
    · simpa [result,absent,same] using reading
  · have license := admission.resolve_left absent
    obtain ⟨p,planned⟩ := planAt_useful reading license
    have sourceEq : p.source = r := Except.ok.inj (p.reading.symm.trans reading)
    have outEq : p.output = result src r := by simp [Plan.output,sourceEq,result,absent]
    constructor
    · rw [remove_at reading,if_neg absent,planned]
      exact congrArg Except.ok outEq
    · rw [← outEq]
      simpa only [sourceEq] using p.fresh
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.remove_useful
