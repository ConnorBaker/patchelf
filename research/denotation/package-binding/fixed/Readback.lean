import FixedSpelling
import ElfInput

open Editor Dynamic PackageBinding

def main (args : List String) : IO Unit := do
  let file :: dst :: old :: newName :: path :: rest := args | throw (IO.userError "missing argv")
  let some slots := rest.mapM String.toNat? | throw (IO.userError "bad GOT slot")
  let src ← IO.FS.readBinFile file
  let old := old.toUTF8
  let newName := newName.toUTF8
  let path := path.toUTF8
  let out ← IO.ofExcept (FixedSpelling.derive src old newName path)
  IO.FS.writeBinFile dst out
  let original ← IO.ofExcept (ElfInput.readSlots src slots)
  let delivered ← IO.FS.readBinFile dst
  let desired := setRunpath (SearchPath.components path true) (rename old newName original)
  unless (← IO.ofExcept (ElfInput.readSlots delivered slots)) == desired do
    throw (IO.userError "original-slot package equation")
  let roles ← IO.ofExcept (observe src)
  let request := setSearchPath false path ∘ replaceNeeded [(old,newName)]
  unless (← IO.ofExcept (observe delivered)) == roles.map request do
    throw (IO.userError "ordered role/name equation")
  IO.println s!"{roles.length} role/name readings, {slots.length} package slots"

#print axioms FixedSpelling.install_spec
#print axioms FixedSpelling.derive_of_original
