import ForceRoleJudge
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.ForceRole
private def run (name : String) (old new text : ByteArray) (rows : Array (Nat × Nat)) (wanted : Bool) : IO Unit := do
  let got := certify old new text rows
  if got.isOk != wanted then throw (IO.userError name)
  IO.println (name,got.isOk)
def main : IO Unit := do
  let old := ByteArray.mk #[0,97,98,0,112,0]
  let new := ByteArray.mk #[0,97,98,0,120,0]
  let text := ByteArray.mk #[120]
  let rows := #[(1,1),(14,2),(29,4),(1,1),(0x6ffffefa,2),(0x12345,77),(7,123),(5,111),(10,6)]
  run "singleton RUNPATH, retained suffix and duplicate" old new text rows true
  run "invalid old path is tolerated" (ByteArray.mk #[0,97,98,0,112]) new text rows true
  run "unreadable retained suffix" (ByteArray.mk #[0,97,98]) new text rows false
  run "dual path rows" old new text (rows.push (15,4)) false
  run "changed nonpath suffix" old (ByteArray.mk #[0,97,99,0,120,0]) text rows false
  run "incorrect requested lookup" old old text rows false
