import Patchelf.CLI.Flags
def main (xs : List String) : IO UInt32 := do
  let head :: rest := xs | return 2
  let some va := head.toNat? | return 2
  Patchelf.CLI.runFlags rest true [⟨va,1⟩]
