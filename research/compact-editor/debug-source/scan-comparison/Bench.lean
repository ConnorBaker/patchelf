import Editor.Dynamic
open Editor Dynamic
def main (args : List String) : IO Unit := do
  let [limit,active] := args | throw (IO.userError "usage")
  let n := limit.toNat!; let stop := active.toNat!
  let cell := fun k => Header.le k ++ Header.le 0x1234
  let b := (List.range n).foldl (fun a i => a ++ cell (if i == stop then 0 else 1)) ByteArray.empty
  let t ← IO.monoNanosNow
  for i in [:20] do
    let result ← IO.ofExcept (wordsIn ⟨true,i%2==0⟩ b)
    unless result.length==stop+1 do throw (IO.userError "extent")
  IO.println (((← IO.monoNanosNow)-t)/20000)
