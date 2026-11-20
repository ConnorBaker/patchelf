import JointChoice
import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView Patchelf.Research.Apps

def main (args : List String) : IO Unit := do
  let input :: output :: text :: rest := args | throw (IO.userError "INPUT OUTPUT TEXT [VA,LENGTH ...]")
  let qs ← rest.mapM fun s => do
    let [a,b] := s.splitOn "," | throw (IO.userError "expected VA,LENGTH")
    let some va := a.toNat? | throw (IO.userError "invalid virtual address")
    let some n := b.toNat? | throw (IO.userError "invalid length")
    pure (Span.mk va n)
  let src ← IO.FS.readBinFile input
  let args : Patchelf.CLI.FlagArgs := { values := [("--set-rpath",.inr text.toUTF8)] }
  let preferred ← try pure (.ok (← Patchelf.CLI.ordinaryPathOutput args {} src true))
    catch e => pure (.error e.toString)
  let dst ← IO.ofExcept (Patchelf.Research.JointWatch.set src qs text.toUTF8 false (fun _ => preferred))
  IO.FS.writeBinFile output dst
