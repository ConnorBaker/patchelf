import TypedFile
import PrefixValidity
import PrefixRelocations
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
namespace CoupledAdd
/-- Name for the locally bound closure in the ordinary file action. -/
def stage (a : FlagArgs) (opts : Options) (input : ByteArray) (original : ElfFile)
    (v : View) (text : ByteArray) (watched keep : List Span) : IO (ByteArray × Option ByteArray) := do
  let goal := (← IO.ofExcept (v.stringRoles input)).map fun rows =>
    if rows.any (fun r => ClassView.pathTag r.1) then
      rows.map (fun r => if ClassView.pathTag r.1 then (29,text) else r)
    else rows.push (29,text)
  let raw ← IO.ofExcept (BootstrapPrefix.insert input text watched keep)
  let ready ← IO.ofExcept (pathBytes a opts input raw (some goal))
  if ready.1 != raw then
    unless (← IO.ofExcept (BootstrapPrefix.routing ready.1)) == (← IO.ofExcept (BootstrapPrefix.routing raw)) do
      throw (IO.userError "publication changes active LOAD routing")
    let areas := (← IO.ofExcept (BootstrapPrefix.oldAreas input)) ++ watched
    unless (← IO.ofExcept (BootstrapPrefix.observed raw areas)) == (← IO.ofExcept (BootstrapPrefix.observed ready.1 areas)) do
      throw (IO.userError "publication changes original addressed package bytes")
  IO.ofExcept <| (validateBytes ready.1).mapError (·.message)
  let final := (← IO.ofExcept ((parse ready.1).mapError parseErrorMessage)).elf
  unless (← IO.ofExcept (Run.dynStrings final .rpath)).isEmpty &&
      (← IO.ofExcept (Run.dynStrings final .runpath)) == [text] do
    throw (IO.userError "named bootstrap ADD differs")
  for tag in [DynTag.needed,.soname] do
    unless (← IO.ofExcept (Run.dynStrings original tag)) == (← IO.ofExcept (Run.dynStrings final tag)) do
      throw (IO.userError "named bootstrap dependency or SONAME changed")
  IO.ofExcept (ClassView.retainRuntimeRelocations input ready.1)
  return ready
end CoupledAdd
