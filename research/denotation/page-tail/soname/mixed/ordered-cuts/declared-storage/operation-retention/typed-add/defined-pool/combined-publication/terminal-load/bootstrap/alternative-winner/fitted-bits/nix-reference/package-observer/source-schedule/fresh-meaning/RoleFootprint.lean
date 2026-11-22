import NameFootprint
open Patchelf Elf ClassView StoredNeeded
namespace StoredMeaning
def rowReads (src : ByteArray) (pool : Span) (rows : Array (Nat × Nat)) :=
  rows.toList.filterMap (fun (tag,i) => if pathStringTag tag then
    ((StringTable.mk (pool.bytes src)).lookup i).map (nameSpan pool i) else none)

private def step (p : ByteArray) (row : Nat × Nat) (acc : PathStrings) : Except String (ForInStep PathStrings) := do
  let (t,i) := row
  if pathStringTag t then
    let text := (StringTable.mk p).lookup i
    need (text.isSome || t == 15 || t == 29) "invalid retained dynamic string"
    return .yield (acc.push (t,text))
  return .yield acc

private theorem scan_eq (xs : List (Nat × Nat)) (f g : (Nat × Nat) → PathStrings → Except String (ForInStep PathStrings))
    (same : ∀ x ∈ xs, ∀ acc, f x acc=g x acc) (init : PathStrings) :
    forIn xs init f=forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons]
    rw [same x (by simp)]
    congr 1
    funext s
    cases s with
    | done r => rfl
    | yield r => exact ih (fun v h => same v (by simp [h])) r

/-- The numeric rows are the independently planned active rows. The required pool names are
    selected at those row indices in the original file, including the new RUNPATH's chosen index. -/
theorem rows_emit (fit : pool.pos+pool.len≤src.size)
    (readable : ∀ x ∈ rows.toList, pathStringTag x.1=true →
      ((StringTable.mk (pool.bytes src)).lookup x.2).isSome=true)
    (rights : Licensed src ws (rowReads src pool rows)) :
    pathRoleStrings (pool.bytes (emit src ws)) rows=pathRoleStrings (pool.bytes src) rows := by
  unfold pathRoleStrings
  simp only [bind_pure,← Array.forIn_toList]
  apply scan_eq (f:=step _) (g:=step _)
  rintro ⟨tag,i⟩ member acc
  by_cases enrolled : pathStringTag tag=true
  · have yes := readable _ member enrolled
    cases e : (StringTable.mk (pool.bytes src)).lookup i with
    | none => simp [e] at yes
    | some value =>
      have kept := lookup_emit e fit rights (by
        apply List.mem_filterMap.mpr; exact ⟨(tag,i),member,by simp [enrolled,e]⟩)
      simp only [step,enrolled,kept,e]
  · simp [step,enrolled]
end StoredMeaning
#print axioms StoredMeaning.rows_emit
