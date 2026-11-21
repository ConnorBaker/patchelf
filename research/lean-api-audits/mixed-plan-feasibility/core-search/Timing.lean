import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  let [file,operand,reps] := args | throw (IO.userError "file provider reps")
  let src ← IO.FS.readBinFile file
  let .ok (some s) := elect src | throw (IO.userError "election")
  for _ in [:reps.toNat!] do
    let then_ ← IO.monoNanosNow
    let result := mixedPathPlan src "$ORIGIN/a".toUTF8 [("libchoice.so".toUTF8,operand.toUTF8)] s
    let msg := match result with
      | .ok ws => s!"ok {ws.length} {hash (emit src ws).data}"
      | .error why => why
    IO.println s!"{file} {operand} {msg} {((← IO.monoNanosNow)-then_)/1000} us"
