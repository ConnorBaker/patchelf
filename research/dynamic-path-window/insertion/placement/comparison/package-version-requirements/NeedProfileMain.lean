import PackageVersionElection
import PackageNeed
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe SharedFormat LocalRoles RoleCore PackageVersions
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

private def render (rows : List Versions.NeedRecord) := (PackageNeed.meaning rows).map fun r =>
  (r.filename.val.map UInt8.toNat,r.revision.toNat,r.aux.map fun a =>
    (a.name.val.map UInt8.toNat,a.hash.toNat,a.flags.toNat,a.other.toNat))

def main (args : List String) : IO Unit := do
  let [mode,file] := args | throw (IO.userError "read|check INPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let input ← IO.ofExcept (RuntimeSymbolBindings.readInput src)
  let sections ← IO.ofExcept (SectionVersions.readSections src input.order input.header)
  let some a ← IO.ofExcept (fromRows src.size input sections .need) | IO.println "absent"
  let run (pool : Versions.Window) := IO.ofExcept (PackageNeed.capture src input.order pool a.table a.count)
  let rt ← run a.runtimePool
  let sh ← run a.linkedPool
  if mode == "read" then
    IO.println (repr (render rt,render sh))
  else if mode == "check" then
    let p ← IO.ofExcept (RelocationNames.prepare src)
    let bytes := "$ORIGIN/lib".toUTF8.data.toList
    if clean : ∀ b ∈ bytes, b ≠ 0 then
      let fresh := RelocationNames.freshRanges p ⟨bytes,clean⟩
      let stored := RelocationNames.storedRanges p
      let clears w := (PackageNeed.permits a.runtimePool rt w,PackageNeed.permits a.linkedPool sh w)
      IO.println (repr (clears stored,clears fresh))
  else throw (IO.userError "expected read or check")
