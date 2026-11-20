import RelocationNames
open ElfDenotation Growth LocalRoles RoleCore RelocationNames
private def display (v : Nat × Name) : Nat × Bool × List Nat :=
  match v.2 with
  | .noName => (v.1,false,[])
  | .named t => (v.1,true,t.val.map UInt8.toNat)
def main (args : List String) : IO Unit := do
  for file in args do
    let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
    for policy in [allEncoded,aarch64Names] do
      match @RelocationNames.observe policy src with
      | .error reason => IO.println ("ERROR " ++ reason)
      | .ok (ordinary,jump) => IO.println ((repr (ordinary.map display,jump.map display)).pretty 1000000)
