import ElfTheory.TableReplacement

open ElfTheory Editor.Header

private def read (src : ByteArray) (word : Nat) : Option (PoolUses.Observation × PoolUses.Observation × List Nat) := do
  let l ← VersionOwners.Runtime.route src
  let before ← Replacement.observe PoolUses.query src
  let (base, full) ← TableReplacement.observe [⟨word, 1⟩] src
  guard (before == base)
  let targets := l.pool :: l.refs.map NeededRead.Ref.word
  let projected := full.2.filter fun (o : PoolUses.Object) =>
    o.2.any fun piece => targets.any piece.1.overlaps
  guard (base == (full.1, projected))
  return (base, full, l.refs.map (fun r : NeededRead.Ref => r.word.pos))

def main (args : List String) : IO Unit := do
  let [old, swapped, pos] := args | throw <| IO.userError "expected two ELFs and an operand offset"
  let some pos := pos.toNat? | throw <| IO.userError "invalid offset"
  let some (a, a', xs) := read (← IO.FS.readBinFile old) pos | throw <| IO.userError "first read failed"
  let some (b, b', ys) := read (← IO.FS.readBinFile swapped) pos | throw <| IO.userError "second read failed"
  unless a' == b' && a != b && a.2.length == 2 && b.2.isEmpty do
    throw <| IO.userError "expected equal extended observations and different ordinary observations"
  IO.println s!"RUNPATH operands {xs} and {ys}, ordinary object occurrences {a.2.length} and {b.2.length}, extended {a'.2.length} on both"
