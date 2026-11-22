import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let bs ← IO.FS.readBinFile args[0]!
  let start ← IO.monoNanosNow
  let mut count := 0
  for i in [:400] do
    let src := bs.set! 7 (UInt8.ofNat (i%4))
    let some s ← IO.ofExcept (pathNameSourceFor .both src) | throw (IO.userError "not elected")
    count := count + (s.worlds.map (·.2.length)).sum
  IO.println s!"{count} {(← IO.monoNanosNow)-start}"
