import Certify
namespace VersionSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded

/-- The only original locations where planned scalar assignments differ. -/
def changes (src : ByteArray) (ws : Words) : List Nat :=
  ws.flatMap fun (s,b) => (List.finRange b.size).filterMap fun j =>
    if src[s.pos+j.val]? == some b[j.val] then none else some (s.pos+j.val)

theorem mem_changes (hw : (s,b) ∈ ws) (j : Fin b.size)
    (different : src[s.pos+j.val]? ≠ some b[j.val]) : s.pos+j.val ∈ changes src ws := by
  apply List.mem_flatMap.mpr ⟨(s,b),hw,?_⟩
  exact List.mem_filterMap.mpr ⟨j,by simp,by simp [different]⟩

theorem clear_iff (base : Licensed src ws []) (s : Span) :
    physical src ws s ↔ s.pos+s.len ≤ src.size ∧
      ∀ p ∈ changes src ws, ¬(s.pos ≤ p ∧ p < s.pos+s.len) := by
  constructor
  · intro h
    refine ⟨(h.2 _ (by simp)).1,?_⟩
    intro p hp inside
    obtain ⟨⟨w,b⟩,hw,hj⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,_,pos⟩ := List.mem_filterMap.mp hj
    split at pos
    · contradiction
    · obtain rfl := Option.some.inj pos
      have kept := (h.2 _ (by simp)).2 (w,b) hw j inside.1 inside.2
      simp [kept] at *
  · intro ⟨fit,ok⟩
    refine ⟨base.1,?_⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst x
    refine ⟨fit,?_⟩
    intro w hw j lo hi
    exact Classical.byContradiction (fun bad => ok _ (mem_changes hw j bad) ⟨lo,hi⟩)

/-- A physical read outside every write window cannot contain a changed byte. -/
def Apart (ws : Words) (s : Span) : Prop :=
  ∀ w ∈ ws, w.1.pos+w.2.size ≤ s.pos ∨ s.pos+s.len ≤ w.1.pos

instance (ws : Words) (s : Span) : Decidable (Apart ws s) := by unfold Apart; infer_instance

private theorem physical_of_apart (base : Licensed src ws []) (fit : s.pos+s.len ≤ src.size)
    (apart : Apart ws s) : physical src ws s := by
  refine ⟨base.1,?_⟩
  intro area member
  obtain rfl : area = s := List.mem_singleton.mp member
  refine ⟨fit,?_⟩
  intro w hw j starts ends
  have boundary := apart w hw
  have valid := j.isLt
  omega

def licensedCell (src : ByteArray) (ws : Words) :
    Except String ((s : Span) → Except String (PLift (physical src ws s))) := do
  if base : Licensed src ws [] then
    let dirty := changes src ws
    return fun s => do
      if fast : s.pos+s.len ≤ src.size ∧ Apart ws s then
        return ⟨physical_of_apart base fast.1 fast.2⟩
      if fits : s.pos+s.len ≤ src.size ∧ ∀ p ∈ dirty, ¬(s.pos ≤ p ∧ p < s.pos+s.len) then
        return ⟨(clear_iff base s).mpr fits⟩
      else throw "unlicensed original version read"
  else throw "incompatible source scalar writes"
end VersionSupport
