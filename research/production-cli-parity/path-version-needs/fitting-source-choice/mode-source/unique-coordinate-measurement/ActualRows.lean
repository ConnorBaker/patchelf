import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for encoded in args do
    let mut rs := #[]
    for pair in encoded.splitOn "," do
      let [t,v] := pair.splitOn "/" | throw (IO.userError "tag/value expected")
      rs := rs.push (t.toNat!,v.toNat!)
    for t in [5,6,10,15,29,0x6ffffffe,0x6ffffff0] do
      IO.println (repr (t,dynamicValue rs t "requested coordinate" "distinct missing sentinel"))
