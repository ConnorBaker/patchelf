import ForceRoleJudge
open Patchelf.Elf Patchelf.Elf.ClassView

private def report (pool : ByteArray) (rows : Array (Nat × Nat)) (text : ByteArray) : String :=
  let refs := (pathRoleStrings pool rows).map fun a => a.map fun (tag,value) => (tag,value.map (fun (s : ByteArray) => s.data.toList))
  let qualified := (Patchelf.Research.ForceRole.certify pool pool text rows).map (fun _ => true)
  (reprStr (refs,qualified)).replace "\n" " "

def main (files : List String) : IO Unit := do
  let pool := ByteArray.mk #[0,120,0,255,0]
  for rows in [#[],#[(200,100)],#[(29,100)],#[(14,100)],#[(29,100),(1,100)],
      #[(200,100),(15,0),(1,1),(1,1),(14,3)],#[(1,0),(29,1)],#[(15,1),(29,1)]] do
    IO.println (report pool rows (ByteArray.mk #[120]))
  for file in files do
    let src ← IO.FS.readBinFile file
    let r : Except String String := do
      let v ← view src
      let role ← v.directStringRole src "origin" "coordinate" "missing"
      let bytes := role.pool.bytes src
      let some (_,index) := role.rows.find? (fun r => pathTag r.1) | throw "path missing"
      let some text := (StringTable.mk bytes).lookup index | throw "path unreadable"
      return report bytes role.rows text
    match r with
    | .ok text => IO.println text
    | .error msg => throw (IO.userError msg)
