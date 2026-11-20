import Incidence
import RowFields
open Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView

private def indexed (xs : Array α) (p : α → Bool) (role missing : String) :
    Except String (α × Nat) := do
  let i ← uniqueIndex xs p role
  let some x := xs[i]? | throw missing
  return (x,i)

/-- The omitted lookup cannot fail after a successful unique occurrence election. -/
theorem uniqueOccurrence_indexed (xs : Array α) (p : α → Bool) (role missing : String) :
    uniqueOccurrence xs p role = indexed xs p role missing := by
  unfold indexed
  rw [← Incidence.original]
  change Incidence.one xs p role = _
  cases h : Incidence.one xs p role with
  | error e => simp [Except.map, Except.bind, Bind.bind]
  | ok xi =>
    rcases xi with ⟨x,i⟩
    have atRow := (Incidence.elected h).1
    simp [Except.map, Except.bind, Bind.bind, atRow]
    rfl

theorem tagValue_indexed (rows : Array (Nat × Nat)) (role missing : String) (tag : Nat) :
    tagValue rows role tag = (do
      let i ← uniqueIndex rows (fun r => r.1 == tag) role
      let some (_,v) := rows[i]? | throw missing
      return v) := by
  unfold tagValue
  rw [uniqueOccurrence_indexed rows (fun r => r.1 == tag) role missing]
  unfold indexed
  cases h : uniqueIndex rows (fun r => r.1 == tag) role with
  | error e => rfl
  | ok i =>
    cases r : rows[i]? with
    | none => simp [r, Except.bind, Bind.bind] <;> rfl
    | some x => simp [r, Except.bind, Bind.bind] <;> rfl

/-- Exact old and new linked-row callbacks supplied to the ordinary replacement. -/
theorem physical_reselect (f : Format) (bs : ByteArray) (span : Span) (rows : Array (Nat × Nat))
    (parsed : f.rows bs span = .ok rows) (p : Nat × Nat → Bool) (role : String) :
    uniqueOccurrence rows p role = (do
      let i ← uniqueIndex rows p role
      let get := f.field bs f.dynamic (span.pos+i*f.dynamic.size)
      return ((get .tag,get .value),i)) := by
  rw [← Incidence.original]
  change Incidence.one rows p role = _
  cases h : Incidence.one rows p role with
  | error e => rfl
  | ok xi =>
    rcases xi with ⟨x,i⟩
    have raw := f.rows_field bs span parsed (Incidence.elected h).1
    simp [Except.map, Except.bind, Bind.bind, raw]
    rfl
end Patchelf.Elf.ClassView
