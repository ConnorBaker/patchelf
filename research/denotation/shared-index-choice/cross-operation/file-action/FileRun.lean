import Patchelf.CLI.Flags
open Patchelf
def main (args : List String) : IO UInt32 := do
  let ids := args.takeWhile (· != "--")
  let parse (s : String) : IO Elf.ClassView.ObjectId := do
    let [table,symbol] := s.splitOn ":" | throw (IO.userError "expected table:symbol")
    let some t := table.toNat? | throw (IO.userError "expected table number")
    let some i := symbol.toNat? | throw (IO.userError "expected symbol number")
    return (t,i)
  CLI.runFlags (args.drop (ids.length+1)) (objects := ← ids.mapM parse)
