import RoleSites
open Patchelf Elf ClassView MappedPathSet I386Image
open OrdinaryNames
private def check (old : ByteArray) (xs : Array (Nat × Nat)) (pool : ByteArray) (ys : Array (Nat × Nat)) := do
  let source ← pathRoleStrings old xs
  let ⟨strings,h⟩ ← getRead (pathRoleStrings pool ys)
  let r : PathNameRole := ⟨⟨0,0⟩,0,[],ys,pool,#[],strings,#[]⟩
  let _ ← role r (requested "new".toUTF8 source) h
  return ()
private def old := "head/live\x00old\x00".toUTF8
private def xs := #[(1,5),(14,5),(15,10)]
private def ys := #[(29,14),(1,5),(14,5)]
private def checkAt (s : String) (rows := ys) := check old xs s.toUTF8 rows
def main : IO Unit := do
  let cases := [
    (checkAt "XXXX/live\x00old\x00new\x00",true),
    (checkAt "XXXX/live\x00old\x00new\x00" #[(29,10),(1,5),(14,5)],false),
    (checkAt "XXXX/Xive\x00old\x00new\x00",false),
    (checkAt "XXXX/live\x00old\x00newx",false),
    (checkAt "XXXX/live\x00old\x00new\x00" #[(14,5),(29,14),(1,5)],false),
    (checkAt "XXXX/live\x00old\x00new\x00" #[(1,5),(29,14),(14,5)],true),
    (check "R\x00".toUTF8 #[(1,0)] "live\x00new\x00R\x00".toUTF8 #[(1,9),(29,5)],true),
    (check "Q\x00".toUTF8 #[(1,0)] "live\x00new\x00R\x00".toUTF8 #[(1,9),(29,5)],false)]
  for (r,b) in cases do
    IO.println (repr r)
    unless r.isOk==b do throw (IO.userError "unexpected site result")
