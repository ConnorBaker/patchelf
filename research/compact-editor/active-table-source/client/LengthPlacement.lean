import WheelDirectory
open Editor Header Dynamic FileReading
namespace LengthPlacement

structure Permission (src : ByteArray) (n : Nat) (ps ss : Array Entry) (metadata : List Area)
    (support : MemorySupport) (spans : List Area) where
  layout : FreshLayout
  choice : ∀ body : ByteArray, body.size = n → freshPlace src body ps ss metadata support spans 4 none (some 4) =
    .ok (layout.pos,layout.va,layout.writes src.size body)
  firstWrites : ∀ body : ByteArray, preserves src spans (layout.writes src.size body) = true

/-- Original readers end before the appended bytes. Only writes to the old file need their permission. -/
theorem permitted (src : ByteArray) (spans : List Area) (l : FreshLayout)
    (bounds : ∀ a ∈ spans, a.stop ≤ src.size) (body : ByteArray) :
    preserves src spans (l.writes src.size body) = preserves src spans l.fixed := by
  have separate (a : Area) (ha : a ∈ spans) (n : Nat) :
      max src.size a.pos ≥ min (src.size+n) a.stop := by have := bounds a ha; omega
  have tail : preserves src spans [(src.size,l.lead ++ body)] = true := by
    simp only [preserves,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true,Bool.or_eq_true]
    exact fun a ha => Or.inl (decide_eq_true (separate a ha _))
  simpa only [FreshLayout.writes,preserves,List.all_append,Bool.and_true] using
    congrArg (preserves src spans l.fixed && ·) tail

def resource (src : ByteArray) (n : Nat) (ps ss : Array Entry) (metadata : List Area)
    (support : MemorySupport) (spans : List Area) : Option (Permission src n ps ss metadata support spans) := do
  let ⟨l,geometry⟩ ← Wheel.acquire (freshLayout src n ps ss metadata support spans 4 none (some 4))
  let ⟨bounds,fixed⟩ ← verified ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans l.fixed = true)
  return ⟨l,fun body hn => by simp only [freshPlace,hn,geometry,okBind]; rfl,
    fun body => (permitted src spans l bounds body).trans fixed⟩
end LengthPlacement
