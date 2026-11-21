import ViaFind

namespace ElfDenotation.FiniteNeed

/-- The first record that already has the expanded name supplies its own id. -/
theorem resident_first_iff [DecidableEq T] (x : T) (rs : List (Resident T)) :
    resident x rs = some object ↔ ∃ pre r post, rs = pre ++ r :: post ∧
      (x ∈ r.names ∧ r.id = object) ∧ ∀ q ∈ pre, x ∉ q.names := by
  let atName (r : Resident T) := if x ∈ r.names then some r.id else none
  have read : resident x rs = rs.findSome? atName := by
    induction rs with
    | nil => rfl
    | cons r rs ih => by_cases h : x ∈ r.names <;> simp [resident,atName,h,ih]
  rw [read,List.findSome?_eq_some_iff]
  simp [atName]

/-- The resident alternative bypasses preparation. On a miss the canonical
    returned identity and the updated alias ledger come from the actual registration. -/
theorem step_first_iff [DecidableEq T] (e : Env T C F) (m : Local T) (rs : List (Resident T))
    {name x : T} {cs : List C} (expanded : e.expand name = .ok x)
    (prepared : resident x rs = none → e.prepare m x = .ok cs) (y : Nat) (next : List (Resident T)) :
    step e m rs name = (.chosen y,next) ↔
      (resident x rs = some y ∧ rs = next) ∨
      (resident x rs = none ∧ ∃ raw, First e.probe cs (.hit raw) ∧ register e x raw rs = (y,next)) := by
  rw [step,expanded]
  cases hr : resident x rs with
  | some z => simp [hr]
  | none =>
    have hit (raw : Nat) : First e.probe cs (.hit raw) ↔ walk e.probe cs = .chosen raw :=
      (first_iff e.probe cs (.ok raw)).symm
    simp [hr,prepared hr,hit]
    cases actual : walk e.probe cs with
    | missing | failed _ => simp [finish]
    | chosen raw => cases he : register e x raw rs with | mk a b => simp [finish,he]

/-- A returned fatal result leaves the resident ledger unchanged, including when a later directory would hit. -/
theorem step_first_fatal [DecidableEq T] (e : Env T C F) (m : Local T) (rs : List (Resident T))
    (expanded : e.expand name = .ok x) (miss : resident x rs = none) (prepared : e.prepare m x = .ok cs)
    (first : First e.probe cs (.fatal fault)) : step e m rs name = (.failed fault,rs) := by
  have stop := (first_iff e.probe cs (.error fault)).mpr first
  simp [step,expanded,miss,prepared,show walk e.probe cs = .failed fault from stop,finish]

end ElfDenotation.FiniteNeed
