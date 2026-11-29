import ElfTheory.CacheEdit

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

/-- The original named, linked and mapped strings interpret each row at its unchanged
    operand. A marked file can keep its descriptor only if the newly elected path agrees. -/
def modeRows? (o : Removal.Original src anyFormat) (name : ByteArray) (tag : Nat) : Option (Bool × List Removal.Row) := do
  let (i,old) ← Editor.Dynamic.Named.pathOccurrence o.rows
  let paths (rs : List Removal.Row) := o.tables.mapM fun t => (Editor.Dynamic.Named.readPath t rs).toOption
  guard ((← paths o.rows).all (· == name))
  if old == tag then return (false,o.rows)
  let rows := o.rows.dropLast.modify i (fun r => (tag,r.2))
  let fresh ← paths rows
  let cached ← (Editor.ResolutionNote.inspect src).toOption
  guard (cached = ⟨none,[]⟩ || fresh.all (· == name))
  return (true,rows)

/-- The public SET uses the existing stopped-table inverse and the original reader
    permissions. A carried NOTE is observed across the same scheduled bytes. -/
def modeFile? (o : Removal.Original src) (live : List Removal.Row) := do
  let p := DynamicRows.image o.root.f (o.root.named.file.bytes src) o.rows live
  o.withWire live fun wire => do
    if reads : Removal.key p.after = Removal.key o.rows ∧ Removal.names o.tables p.after = some o.lines then
      let f ← o.place? p.after p.bytes wire o.lines reads.1 reads.2 false
      discard <| CacheEdit.retained? src [(o.root.named.file.pos,p.bytes)]
      return f.val
    else none

end ElfTheory.PathOperation
