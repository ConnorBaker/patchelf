import First

namespace ElfDenotation.FiniteNeed

def offered : Probe F → Option (Except F Nat)
  | .continue => none
  | .fatal e => some (.error e)
  | .hit x => some (.ok x)

theorem walk_find (probe : C → Probe F) (cs : List C) :
    walk probe cs = (cs.findSome? (offered ∘ probe)).elim .missing reply := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases h : probe c <;> simp [walk,h,offered,reply,ih]

theorem first_iff (probe : C → Probe F) (cs : List C) (v : Except F Nat) :
    walk probe cs = reply v ↔ First probe cs (stopping v) := by
  have hit : ∀ c, (offered ∘ probe) c = some v ↔ probe c = stopping v := fun c => by
    cases h : probe c <;> cases v <;> simp [offered,stopping,h]
  have skip : ∀ c, (offered ∘ probe) c = none ↔ probe c = .continue := fun c => by
    cases h : probe c <;> simp [h,offered]
  rw [walk_find]
  have reflect (o : Option (Except F Nat)) : o.elim .missing reply = reply v ↔ o = some v := by
    cases o with
    | none => cases v <;> simp [reply]
    | some w => cases w <;> cases v <;> simp [reply]
  simp only [reflect,List.findSome?_eq_some_iff,hit,skip,First]

end ElfDenotation.FiniteNeed
