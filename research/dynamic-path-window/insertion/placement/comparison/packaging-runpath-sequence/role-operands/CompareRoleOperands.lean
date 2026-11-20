import RoleOperands
open ElfDenotation Growth LocalRoles RoleCore EagerVersym
local instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names
private def load (file : String) := Buffer.ofByteArray <$> IO.FS.readBinFile file

def main (args : List String) : IO Unit := do
  let [left,right] := args | throw (IO.userError "expected two ELF files")
  let a ← load left
  let b ← load right
  let ag ← IO.ofExcept (RelocationNames.geometry a)
  let bg ← IO.ofExcept (RelocationNames.geometry b)
  let (ar,an,ae) ← IO.ofExcept (RoleOperands.observe a)
  let (br,bn,be) ← IO.ofExcept (RoleOperands.observe b)
  let addr (x : Option RoleData) := x.map Prod.fst
  IO.println s!"JMPREL={repr (addr ag.2)},{repr (addr bg.2)} geometry={decide (ag=bg)} rows={decide (ar=br)} names={decide (an=bn)} eager={decide (ae=be)} projection={decide (ar=br) && decide (an=bn) && decide (ae=be)}"
