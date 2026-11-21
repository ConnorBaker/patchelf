import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements

def main (args : List String) : IO Unit := do
  let [file, operand, reps] := args | throw (IO.userError "file, provider and repetitions required")
  let src ← IO.FS.readBinFile file
  let .ok (some s) := elect src | throw (IO.userError "source role election")
  let request ← IO.mkRef operand
  let sink ← IO.mkRef (false,false)
  for _ in [:reps.toNat!] do
    let t ← IO.monoNanosNow
    let name ← request.get
    let pairs := [("libchoice.so".toUTF8,name.toUTF8)]
    sink.set ((occurrencePlan src pairs s).isOk,false)
    let n ← IO.monoNanosNow
    let name ← request.get
    let pairs := [("libchoice.so".toUTF8,name.toUTF8)]
    let previous ← sink.get
    sink.set (previous.1,(mixedPathPlan src "$ORIGIN/a".toUTF8 pairs s).isOk)
    let f ← IO.monoNanosNow
    let (v,z) ← sink.get
    IO.println s!"{v} {z} {(n-t)/1000} {(f-n)/1000}"
