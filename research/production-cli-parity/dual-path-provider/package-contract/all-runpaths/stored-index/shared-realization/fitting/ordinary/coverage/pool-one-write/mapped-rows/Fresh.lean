import Registered
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource

def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let raw := "$ORIGIN/../lib".toUTF8
    let some origin ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no original")
    let out ← IO.ofExcept (Single.moveRawPool src origin raw true)
    let names := match pathNameSource out with
      | .ok (some s) => toString s.worlds.length
      | .ok none => "absent"
      | .error why => why
    let checked := match check src origin raw true out with
      | .ok _ => "accepted"
      | .error why => why
    let before ← IO.ofExcept (MappedCertificate.roster src)
    let after ← IO.ofExcept (MappedCertificate.roster out)
    IO.println s!"{(System.FilePath.mk file).fileName.getD ""} original {before}, final {after}, fresh roles {names}, raw target check {checked}"
