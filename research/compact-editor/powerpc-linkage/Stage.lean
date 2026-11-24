import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image image Image.ps Image.relocationReads sourcePages from Editor.Dynamic

/-- The actual glibc secure-PLT words and code/table ranges, read through the ordinary pre-edit routine. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "supply the upstream GNU32 executable"
  let b ← IO.FS.readBinFile path
  let .ok out := (do
    let v ← image b
    Image.relocationReads v b (sourcePages (Image.ps v) none) true) | throw <| IO.userError "unexpected refusal"
  let covers := fun (xs : List Area) a => xs.any (·.covers a)
  let targets : List Area := [⟨0x100107fc,8⟩,⟨0x10010804,12⟩,⟨0x100107f4,4⟩]
  let retained : List Area := [⟨0x100107f8,12⟩,⟨0x10010804,12⟩,⟨0x10000310,0x330⟩,⟨0x10000294,48⟩]
  unless targets.all (covers out.destinations) && retained.all (covers out.ranges) do
    throw <| IO.userError "missing loader writes or source extents"
  return 0
