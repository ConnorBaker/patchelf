import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView PathVersionNeeds
def main (args : List String) : IO Unit := do
  let [f] := args | throw <| IO.userError "FILE"
  let b ← IO.FS.readBinFile f
  let some s ← IO.ofExcept (pathNameSource b) | throw <| IO.userError "outside family"
  let m ← IO.ofExcept (atSource b s)
  let vs ← IO.ofExcept (importsAt b s m)
  for ((page,roles),(_,bindings)) in s.worlds.zip vs do
    for (r,imports) in roles.zip bindings do
      let showOne := fun (u : Nat × Nat × Nat × Import) =>
        let req := match u.2.2.2.binding with
        | .exact _ _ => "exact"
        | .imported x => (String.fromUTF8? x.provider).getD "" ++ "@" ++ (String.fromUTF8? x.names.1).getD ""
        (u.1,u.2.1,u.2.2.1,(String.fromUTF8? u.2.2.2.name).getD "",req)
      IO.println <| repr (page,r.rows.any (·.1 == 0x6ffffffc),r.uses.size,imports.size,
        (imports.extract 0 2).map showOne)
