import ElfTheory.Removal

namespace ElfTheory.PathOperation

def common? [BEq α] (views : List α) : Option α := do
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

/-- Each original table interprets the same NEEDED rows. A provider probe needs
    their agreement once a directory actually uses those names. -/
def input? (src : ByteArray) : Option (Option (Nat × ByteArray × List ByteArray × Bool)) := do
  let o ← Removal.original? src true
  let (tag, old) ← effective? o
  let some tag := tag | return none
  let needs ← o.lines.head?
  return some (tag, old, needs, o.lines.all (· == needs))

end ElfTheory.PathOperation
