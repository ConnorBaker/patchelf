import RolePlacementOperations
open ElfDenotation Growth LocalRoles
private def key : RoleCore.Name → String
 | .noName => "NoName"
 | .named t => "Name:" ++ reprStr (t.val.map UInt8.toNat)
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names
def main (args : List String) : IO Unit := do
  match args with
  | [source,target] =>
    let src := Buffer.ofByteArray (← IO.FS.readBinFile source)
    let dst := Buffer.ofByteArray (← IO.FS.readBinFile target)
    let a ← IO.ofExcept (RelocationNames.geometry src)
    let b ← IO.ofExcept (RelocationNames.geometry dst)
    let na ← IO.ofExcept (RelocationNames.observe src)
    let nb ← IO.ofExcept (RelocationNames.observe dst)
    let norm := fun (p : List (Nat × RoleCore.Name) × List (Nat × RoleCore.Name)) =>
      (p.1.map (fun (i,n) => (i,key n)), p.2.map (fun (i,n) => (i,key n)))
    IO.println s!"wholeRoleGeometrySame={decide (a=b)};nameInputsSame={decide (norm na=norm nb)}"
  | _ => throw (IO.userError "SOURCE TARGET")
