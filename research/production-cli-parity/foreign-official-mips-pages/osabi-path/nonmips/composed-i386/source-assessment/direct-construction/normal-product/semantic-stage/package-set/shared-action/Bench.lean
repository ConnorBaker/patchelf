import Compatibility
import Patchelf.Elf.PathSymbolNames
open Patchelf Elf ClassView
abbrev Checker := List StringRefs → List StringRefs → Option (Nat × ByteArray) → List (ByteArray × ByteArray) → Except String Unit

@[noinline] def bench (label : String) (check : Checker) (old fresh : List StringRefs) (req : Option (Nat × ByteArray)) (names : List (ByteArray × ByteArray)) (n : Nat) : IO Unit := do
  let start ← IO.getNumHeartbeats
  let clock ← IO.monoNanosNow
  let mut ok := 0
  for _ in [:n] do
    if (check old fresh req names).isOk then ok := ok+1
  let stop ← IO.getNumHeartbeats
  let endTime ← IO.monoNanosNow
  IO.println s!"{label} {ok}/{n} smallAlloc={stop-start} nanoseconds={endTime-clock}"

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile "../source.elf"
  let old ← IO.ofExcept (do (← view src).stringRoles src pathStringTag)
  let text := "$ORIGIN/libs".toUTF8
  let req := some (29,text)
  let new := old.map (·.push (29,text))
  let n := (args.headD "1000").toNat!
  for (label,c) in [("legacy",oldCheck),("candidate",checkPathRoleRequest)] do
    bench (label++"/actual") c old new req [] n
    bench (label++"/retained-error") c new (new.map (fun _ => #[])) req [] n
    bench (label++"/missing-last-role") c old new.dropLast req [] n
    bench (label++"/removal") c new old none [] n
    let renamed := [("libc.so.6".toUTF8,"libc.so.6".toUTF8)]
    bench (label++"/replace") c old new req renamed n
