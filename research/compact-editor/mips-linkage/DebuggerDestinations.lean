import Editor.Linkage

namespace O32.Debug

/-- Glibc's single selected startup destination is always included in the
    footprint that also retains every musl store. -/
theorem glibc_mem {absolute : Option Nat} {xs : List Nat} {d : Nat}
    (selected : (xs.getLast? <|> absolute) = some d) :
    d ∈ (absolute.toList ++ xs).eraseDups := by
  rw [List.mem_eraseDups, List.mem_append]
  cases h : xs.getLast? with
  | none =>
    left
    simpa [h] using selected
  | some x =>
    have : x = d := by simpa [h] using selected
    exact .inr (this ▸ List.mem_of_getLast? h)

/-- The erased caller-supplied agreement recovers exactly the old singleton,
    including for zero or multiple relative records in either interpretation. -/
theorem oldTargets (d : Nat) (xs : List Nat) (musl : Bool)
    (agree : ∀ x ∈ xs, x = d) :
    (if musl then (d :: xs).eraseDups else (xs.getLast? <|> some d).toList) = [d] := by
  have discard : (xs.filter fun x => !(x == d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [agree x hx]
  cases musl with
  | true => simp [List.eraseDups_cons, discard]
  | false =>
    cases h : xs.getLast? with
    | none => rfl
    | some x => simp [agree x (List.mem_of_getLast? h)]

end O32.Debug

namespace O32.Debug
open Editor Header Dynamic Dynamic.Linkage

private def protectedWords (ps : Array Entry) (worlds : List Nat) (primary : Area)
    (targets : List Nat) : Except String (List Area) := do
  let mut writes := [primary]
  for va in targets do
    let _ ← words ps worlds va 4
    let cell : Area := ⟨va,4⟩
    require (!primary.overlaps cell) "overlapping MIPS linkage tables"
    writes := writes ++ [cell]
  return writes

theorem oldWrites (ps : Array Entry) (worlds : List Nat) (primary : Area)
    (d : Nat) (xs : List Nat) (musl : Bool) (agree : ∀ x ∈ xs, x = d) :
    protectedWords ps worlds primary
      (if musl then (d :: xs).eraseDups else (xs.getLast? <|> some d).toList) = (do
        let _ ← words ps worlds d 4
        let cell : Area := ⟨d,4⟩
        require (!primary.overlaps cell) "overlapping MIPS linkage tables"
        return [primary,cell]) := by
  rw [oldTargets d xs musl agree]
  cases h : words ps worlds d 4 <;> cases k : primary.overlaps ⟨d,4⟩ <;>
    simp [protectedWords, h, k, require, bind, Except.bind] <;> rfl

end O32.Debug
