import Patchelf.Elf.PrintedRunpath
open Patchelf.Elf.ClassView
private def image (n stop : Nat) := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8*n)
  for i in [:n] do
    out := out ++ ByteArray.mk #[if i == stop then 0 else 1,0,0,0,7,0,0,0]
  return out
def main (args : List String) : IO Unit := do
  let [family] := args | throw <| IO.userError "dense or printed"
  let f : Format := ⟨false,false⟩
  for (n,stop,reps) in [(4,0,4096),(4,2,4096),(4096,0,4096),(32768,0,4096),(32768,2,4096),(4096,4095,4),(32768,32767,2)] do
    if family == "printed" && stop > 8192 then continue
    let bs := image (n+1) stop
    for _ in [:4] do
      let start ← IO.monoNanosNow
      let mut total := 0
      for j in [:reps] do
        let span : Span := ⟨0,8*(n+j%2)⟩
        let got := if family == "dense" then (f.rows bs span).toOption.map Array.size
                   else (PrintPath.runtimeRows bs f span).toOption.map List.length
        total := total+got.getD 0
      let elapsed := (← IO.monoNanosNow) - start
      unless total == reps*stop do throw <| IO.userError "row count mismatch"
      IO.println s!"{family} {n} {stop} {reps} {elapsed}"
