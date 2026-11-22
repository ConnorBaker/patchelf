import Patchelf.CLI.Flags
def main (argv : List String) : IO UInt32 := do
  let pos :: opts := argv | return 2
  let some va := pos.toNat? | return 2
  Patchelf.CLI.runFlags opts true [⟨va,1⟩]
