import RelocationNames
open ElfDenotation Growth LocalRoles
private def key : RoleCore.Name → String
 | .noName => "NoName"
 | .named t => "Name:" ++ reprStr (t.val.map UInt8.toNat)
instance : ElfDenotation.RelocationNames.QueryPolicy := ElfDenotation.RelocationNames.aarch64Names
def main (args : List String) : IO Unit := do
  match args with
  | [source,target] =>
    let a ← IO.ofExcept (RelocationNames.observe (Buffer.ofByteArray (← IO.FS.readBinFile source)))
    let b ← IO.ofExcept (RelocationNames.observe (Buffer.ofByteArray (← IO.FS.readBinFile target)))
    let norm := fun (p : List (Nat × RoleCore.Name) × List (Nat × RoleCore.Name)) =>
      (p.1.map (fun (i,n) => (i,key n)), p.2.map (fun (i,n) => (i,key n)))
    IO.println s!"MAIN={a.1.length};PLT={a.2.length};same={decide (norm a = norm b)}"
  | _ => throw (IO.userError "SOURCE TARGET")
