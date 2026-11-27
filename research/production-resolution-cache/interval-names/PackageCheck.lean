import CoreRouted
import ElfTheory.Replacement
open Editor Editor.Header ElfTheory
def run (src : ByteArray) : IO Unit := do
  let some o := Removal.original? src | throw <| IO.userError "norows"
  let some n := o.lines.head?.bind List.head? | throw <| IO.userError "missing dep"
  let op := fun x => if x == n then "q".toUTF8 else x
  let original := Replacement.applyWith? Replacement.retained PoolUses.query src op
  let direct := CoreRouted.apply CoreRouted.retained PoolUses.query src op
  unless direct == original && direct.isSome && direct != some src do throw <| IO.userError "different file"
  let some result := Removal.filterPlan? src (.needed [n]) | throw <| IO.userError "no row removal"
  let writes : Writes := [(result.input.root.named.file.pos,result.raw)]
  unless IntervalAssignments.feasible src writes result.extra &&
    emit src writes == result.output && Removal.edit? src [n] == some result.output do
    throw <| IO.userError "different row output"
  IO.println s!"exact ordinary replacement and removal of {n}, {src.size} original bytes"


def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "file"
  run (← IO.FS.readBinFile path)
