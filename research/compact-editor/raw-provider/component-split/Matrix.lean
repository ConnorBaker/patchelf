import Editor.SearchPath
def strings (n : Nat) : List (List UInt8) :=
  match n with
  | 0 => [[]]
  | k+1 => [0,47,58,255].flatMap fun b => (strings k).map (b :: ·)
def main : IO Unit := do
  for k in [:7] do
    for xs in strings k do
      for trailing in [false,true] do
        let result := Editor.SearchPath.components ⟨xs.toArray⟩ trailing
        IO.println (repr (result.map fun s => s.data.toList))
