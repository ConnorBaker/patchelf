import Operand
open Patchelf Elf ClassView CLI EntryObservation
def main (args : List String) : IO UInt32 := do
  let hints :: obs :: src :: rest := args | throw (IO.userError "hint obs src args")
  let enrolled := if obs=="none" then [] else if obs=="byte" then
    [FileConsumer.retain "observed byte" (fun b => (·.2.2) <$> sample b)]
    else [FileConsumer.retain "exit bit" exitBit]
  let h := if hints == "none" then none else if hints=="empty" then some (fun _ => [])
    else some (fun b => site b (if hints=="wrong" then 1 else 0))
  runFlags (rest++[src]) false (fun _ => enrolled) (fun _ => h)
