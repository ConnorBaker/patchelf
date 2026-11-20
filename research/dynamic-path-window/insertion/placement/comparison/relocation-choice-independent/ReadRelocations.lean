import RelocationPublic
open ElfDenotation Growth LocalRoles RoleCore
private def display (v : Nat × Name) : Nat × Bool × List Nat :=
  match v.2 with
  | .noName => (v.1,false,[])
  | .named t => (v.1,true,t.val.map UInt8.toNat)
def main (args : List String) : IO Unit := do
  for path in args do
    let file := Buffer.ofByteArray (← IO.FS.readBinFile path)
    match RelocationNames.observe file with
    | .error message => IO.println ("ERROR " ++ message)
    | .ok (ordinary,jump) => IO.println (repr (ordinary.map display,jump.map display))
