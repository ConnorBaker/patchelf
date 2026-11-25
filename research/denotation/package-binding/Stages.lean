import WheelFile
import ElfInput

open Editor Header Dynamic

/- The first four lines of stages.args name the original file, old dependency,
new dependency and RUNPATH. Each remaining line enrolls a decimal GOT address. -/
#eval show IO Unit from do
  let file :: old :: newName :: path :: siteTexts := (← IO.FS.lines "stages.args").toList
    | throw (IO.userError "missing original, dependency names or RUNPATH")
  let some sites := siteTexts.mapM String.toNat? | throw (IO.userError "invalid slot")
  unless !sites.isEmpty do throw (IO.userError "no call sites")
  let src ← IO.FS.readBinFile file
  let path := path.toUTF8
  let some names ← IO.ofExcept (pathNames? src true) | throw (IO.userError "no named path")
  let some first := FitPath.assignment src path names true | throw (IO.userError "SET constructor declined")
  let mid := emit src first.val.2
  let some second := Wheel.second mid old.toUTF8 newName.toUTF8 | throw (IO.userError "REPLACE constructor declined")
  let out := emit mid second.val
  let initial ← IO.ofExcept (PackageBinding.ElfInput.readSlots src sites)
  let final ← IO.ofExcept (PackageBinding.ElfInput.readSlots out sites)
  let target := PackageBinding.setRunpath (SearchPath.components path true)
    (PackageBinding.rename old.toUTF8 newName.toUTF8 initial)
  unless final == target do throw (IO.userError "predicted file differs at the registered package observations")
  let widths := fun (ws : Writes) => ws.map fun (pos,data) => (pos,data.size)
  IO.println s!"SET {widths first.val.2}, REPLACE {widths second.val}, {sites.length} call slots"
  IO.FS.writeBinFile "stages.mid" mid
  IO.FS.writeBinFile "stages.out" out
