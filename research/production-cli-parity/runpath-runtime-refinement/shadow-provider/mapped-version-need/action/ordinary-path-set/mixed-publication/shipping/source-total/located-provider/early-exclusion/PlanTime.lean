import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  let [file, operand, reps] := args | throw (IO.userError "args")
  let src ← IO.FS.readBinFile file
  let .ok (some s) := elect src | throw (IO.userError "elect")
  for _ in [:reps.toNat!] do
    let now ← IO.monoNanosNow
    let val := mixedPathPlan src "$ORIGIN/a".toUTF8 [("libchoice.so".toUTF8,operand.toUTF8)] s
    let msg := match val with
      | .ok ws => s!"ok {ws.length} words"
      | .error e => e
    IO.println s!"{operand} {msg} {((← IO.monoNanosNow)-now)/1000} us"
