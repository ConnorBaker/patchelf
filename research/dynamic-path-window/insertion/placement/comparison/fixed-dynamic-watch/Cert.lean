import CheckedGapInsertion
open ElfDenotation Growth DirectBoundary InsertionContext LocalRoles RoleCore
def main (args : List String) : IO Unit := do
  let file :: targets := args | throw (IO.userError "source and targets")
  let input := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let before ← IO.ofExcept (readBoundary input)
  let watch ← IO.ofExcept (InsertionContext.watch input before)
  let txt := "$ORIGIN/lib".toUTF8.data.toList
  if clean : ∀ b ∈ txt, b ≠ 0 then
    for target in targets do
      let out := Buffer.ofByteArray (← IO.FS.readBinFile target)
      let answer := do
        let after ← readBoundary out
        let _ ← CheckedGapInsertion.certify before after (some (.runpath,⟨txt,clean⟩)) watch
        return true
      IO.println (repr (target,watch.address,watch.size,answer))
