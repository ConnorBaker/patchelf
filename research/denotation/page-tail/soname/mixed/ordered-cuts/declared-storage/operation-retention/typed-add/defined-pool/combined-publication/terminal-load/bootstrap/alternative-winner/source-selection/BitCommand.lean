import EntryObservation
open Patchelf CLI Elf EntryObservation
def main (args : List String) : IO UInt32 := do
  let mode :: enrolled :: file :: arguments := args | throw (IO.userError "mode profile file argv")
  if mode == "predict" then
    let src ← IO.FS.readBinFile file
    let (bit,b,f,m) ← IO.ofExcept (forecast src "x".toUTF8)
    let projection := fun n : Nat => (n >>> bit) &&& 1
    IO.println s!"{bit} {b} {f} {m} {projection b == projection f} {projection b == projection m}"
    return 0
  let consumers := match enrolled with
    | "bit" => [FileConsumer.retain "entry exit" exitBit]
    | "byte" => [FileConsumer.retain "entry operand" (fun b => (·.2.2) <$> sample b)]
    | _ => []
  runFlags arguments false (fun p => if p.toString == file then consumers else [])
