import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView
def main (args : List String) : IO UInt32 := do
  let [left,right] := args | return 2
  let a := osPathPayloads (← IO.FS.readBinFile left)
  let b := osPathPayloads (← IO.FS.readBinFile right)
  match a,b with
  | .ok x,.ok y => IO.println s!"equal={x == y}; counts={x.size}/{y.size}"
  | .error e,_ => IO.println s!"source error={e}"
  | _,.error e => IO.println s!"output error={e}"
  return 0
