import RolePlacementOperations
open ElfDenotation Growth LocalRoles TypedRelocations RelocationNames
local instance : QueryPolicy := aarch64Names
private def nameValue : RoleCore.Name → Option (List Nat)
  | .noName => none
  | .named t => some (t.val.map UInt8.toNat)
private def location (r : RuntimeRoles.Range src order programs role) :=
  (r.extent.address,r.extent.offset,r.extent.size,r.rows.map fun row =>
      (row.site.toNat,row.typeCode.toNat,row.rawSymbol.toNat,row.addend.toInt))
def main (args : List String) : IO Unit := do
  for path in args do
    let src := Buffer.ofByteArray (← IO.FS.readBinFile path)
    IO.println path
    match RuntimeRoles.capture src with
    | .error err => IO.println err
    | .ok r => IO.println (reprStr (r.main.map location,r.plt.map location))
    match RelocationNames.observe src with
    | .error err => IO.println err
    | .ok (a,b) =>
      let key (x : Nat × RoleCore.Name) := (x.1,nameValue x.2)
      IO.println (reprStr (a.map key,b.map key))
