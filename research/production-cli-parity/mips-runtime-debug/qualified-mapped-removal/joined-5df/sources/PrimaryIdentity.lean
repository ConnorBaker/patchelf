import Patchelf.Elf.ClassNeeded
namespace Patchelf.Elf.ClassView.MipsRemoval

/-- The production planner reads source metadata and generates candidate row assignments.
    This certificate captures its result before any assignments are applied. -/
structure Primary (src name : ByteArray) where
  plan : NeededRemovalPlan src
  planned : planNeededRemoval src [name] false = .ok plan
  linked : plan.source.dynamicStrings src = .ok plan.before
  stable : (keptDynamicStrings [name] false plan.before == plan.before) = true

abbrev Primary.v (p : Primary src name) := p.plan.source
abbrev Primary.refs (p : Primary src name) := p.plan.before

theorem Primary.header (p : Primary src name) : view src = .ok p.v := p.plan.selected

theorem Primary.identity (p : Primary src name) : removeDynamicStringsBytes src [name] false = .ok src := by
  simp only [removeDynamicStringsBytes,List.isEmpty_cons,Bool.and_false,Bool.false_eq_true,↓reduceIte,p.planned,
    Bind.bind,Except.bind,p.stable,Pure.pure,Except.pure]

private theorem bind_ok {x : Except String α} {f : α → Except String β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind,Except.bind]

theorem linked_of_plan {src : ByteArray} {names : List ByteArray} {p : NeededRemovalPlan src}
    (h : planNeededRemoval src names false = .ok p) : p.source.dynamicStrings src = .ok p.before := by
  simp only [planNeededRemoval,bind_ok] at h
  obtain ⟨v,_,_,_,_,_,refs,linked,_,_,_,_,_,_,_,_,result⟩ := h
  cases result
  exact linked

def Primary.capture (src name : ByteArray) : Except String (Primary src name) := do
  let ⟨p,planned⟩ ← StoredNeeded.marked (planNeededRemoval src [name] false)
  if stable : keptDynamicStrings [name] false p.before == p.before then
    return ⟨p,planned,linked_of_plan planned,stable⟩
  throw "requested removal changes the source reference sequence"
end Patchelf.Elf.ClassView.MipsRemoval
