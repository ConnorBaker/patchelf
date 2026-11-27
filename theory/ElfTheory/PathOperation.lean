import ElfTheory.Removal

namespace ElfTheory.PathOperation

private def common? [BEq α] (views : List α) : Option α := do
  let x ← views.head?
  guard (views.all (· == x))
  return x

/-- RUNPATH takes precedence. Each table interprets the last elected operand.
    A present empty string still has a tag. -/
def effective? (o : Removal.Original src anyFormat) : Option (Option Nat × ByteArray) := do
  let tag := if (NeededRead.values o.rows 29).isEmpty then 15 else 29
  let paths ← Removal.roleNames tag o.tables o.rows
  let old ← common? (paths.map (fun names => names.getLast?.getD .empty))
  return ((paths.head?.bind List.getLast?).map (fun _ => tag), old)

/-- The named, linked and mapped dependency sequences share the search.
    With no directory to probe, the named list alone supplies the input. -/
def input? (src : ByteArray) : Option (Option (Nat × ByteArray × List ByteArray)) := do
  let o ← Removal.original? src true
  let (tag, old) ← effective? o
  let some tag := tag | return none
  let needs ← if old.isEmpty then o.lines.head? else common? o.lines
  return some (tag, old, needs)

end ElfTheory.PathOperation
