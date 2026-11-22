import Patchelf.Elf.MappedPathSet
open Patchelf Patchelf.Elf ClassView MappedPathSet
namespace InspectOnce

abbrev Checked (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (empty := false) := {b : ByteArray // ∃ t, pathNameSource b = .ok (some t) ∧
      checkElected src s t text force b empty = .ok b}

private theorem unitBind {x : Except ε Unit} {k : Unit → Except ε α} :
    (x >>= k) = .ok y ↔ x = .ok () ∧ k () = .ok y := by cases x <;> simp [bind,Except.bind]

theorem witnessed (h : check src s text force out empty = .ok result) : ∃ t,
    pathNameSource result = .ok (some t) ∧ checkElected src s t text force result empty = .ok result := by
  obtain ⟨_,rest⟩ := unitBind.mp h
  rcases seen : pathNameSource out with e | _ | t <;> simp [seen,bind,Except.bind,throw] at rest
  have eq : result = out := by
    have after := rest
    unfold checkElected at after
    simp only [unitBind] at after
    exact (Except.ok.inj after.2.2.2.2.2).symm
  subst result
  exact ⟨t,seen,rest⟩

def inspect (src : ByteArray) (s : PathNameSource) (text : ByteArray) (force : Bool)
    (out : ByteArray) (empty := false) : Except String (Checked src s text force empty) := do
  let ⟨result,h⟩ ← StoredNeeded.marked (check src s text force out empty)
  return ⟨result,witnessed h⟩

theorem erase (src s text force out empty) :
    (inspect src s text force out empty).map Subtype.val = check src s text force out empty := by
  let lift {α : Type} {P : α → Prop} (x : Except String α) (f : ∀ a, x = .ok a → P a) :
      Except String {a // P a} := do
    let ⟨a,h⟩ ← StoredNeeded.marked x
    return ⟨a,f a h⟩
  have eq {α : Type} {P : α → Prop} (x : Except String α) (f : ∀ a, x = .ok a → P a) :
      (lift x f).map Subtype.val = x := by cases x <;> rfl
  exact eq (check src s text force out empty) (fun _ h => witnessed h)

#print axioms witnessed
#print axioms erase
end InspectOnce
