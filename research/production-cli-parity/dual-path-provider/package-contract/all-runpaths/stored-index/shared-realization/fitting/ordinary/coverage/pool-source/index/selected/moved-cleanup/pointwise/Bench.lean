import MovedCleanup
open Patchelf Elf ClassView StoredNeeded PoolIndex
@[noinline] def compareOne (point : Bool) (src : ByteArray) (r : Moved.Result src raw) :
    IO (Nat × Nat × Nat × Nat) := do
  let start ← IO.monoNanosNow
  let ws ← IO.ofExcept (if point then .ok (Pointwise.words r.occurrences r.protectedRanges) else
    Pointwise.scan (SourceReads.actual r.middle) r.protectedRanges r.occurrences [])
  let planned ← IO.monoNanosNow
  unless decide (LicensedAfter src r.priorWords ws r.protectedRanges) do throw (IO.userError "license")
  let checked ← IO.monoNanosNow
  let out := emit r.middle ws
  unless out==r.clean do throw (IO.userError "different entire output")
  let finished ← IO.monoNanosNow
  return (ws.length,planned-start,checked-planned,finished-checked)
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "FILE")
  let src ← IO.FS.readBinFile path
  let r ← IO.ofExcept (Moved.qualify src "$ORIGIN/../lib".toUTF8)
  for i in [:12] do
    let point := i%4==0 || i%4==3
    let (words,plan,rights,copy) ← compareOne point src r
    IO.println s!"{point} {words} {plan} {rights} {copy}"
