import Patchelf.Elf.PrintedRunpath
open Patchelf.Elf.ClassView

@[extern "native_prefix_thread_clock"] opaque threadClock : IO UInt64

/-- First element value, last tag and length force an actual result row and its extent. -/
private def rows (xs : Array (Nat × Nat)) : String :=
  s!"rows:{xs.size}:{(xs[0]?.map Prod.snd).getD 0}:{(xs.back?.map Prod.fst).getD 0}"

@[noinline] private def sample (family : String) (inputs : Array ByteArray) (j width : Nat) : String :=
  let src := inputs[j%2]!
  let span : Span := ⟨256,width⟩
  let f : Format := ⟨true,false⟩
  let got := if family == "cli" then (PrintPath.read src).map fun value =>
               match value with
               | none => "none"
               | some bytes => "path:" ++ (String.fromUTF8? bytes).getD "invalid"
             else if family == "printRows" then (PrintPath.runtimeRows src f span).map fun xs =>
               s!"rows:{xs.length}:{(xs.head?.map Prod.snd).getD 0}:{(xs.getLast?.map Prod.fst).getD 0}"
             else (f.rows src span (family != "permissive")).map rows
  match got with
  | .ok text => text
  | .error why => "error:" ++ why

def main (args : List String) : IO Unit := do
  let [family,a,b,width,argsReps] := args | throw (IO.userError "family, two files, width, repetitions required")
  let some width := width.toNat? | throw (IO.userError "invalid width")
  let some reps := argsReps.toNat? | throw (IO.userError "invalid repetitions")
  let src := #[← IO.FS.readBinFile a,← IO.FS.readBinFile b]
  let x := sample family src 0 width
  let y := sample family src 1 width
  IO.println x
  IO.println y
  for _ in [:3] do
    let start ← IO.monoNanosNow
    let cstart ← threadClock
    let mut check : UInt64 := 0
    for i in [:reps] do
      check := check + hash (sample family src i width)
    let cpu := (← threadClock) - cstart
    let actual := (← IO.monoNanosNow) - start
    unless check == (hash x)*(UInt64.ofNat ((reps+1)/2)) + (hash y)*(UInt64.ofNat (reps/2)) do
      throw (IO.userError "result changed")
    IO.println s!"{actual} {cpu} {check}"
