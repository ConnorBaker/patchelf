import EagerRehomeSequence
open ElfDenotation Growth LocalRoles RoleCore
def main (args : List String) : IO Unit := do
  let [input,middle,final] := args | throw (IO.userError "INPUT MIDDLE FINAL")
  let text : Text := ⟨"shared".toUTF8.data.toList,by decide⟩
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let printValues (label : String) (bytes : Buffer) := do
    IO.println s!"{label} {repr (EagerVersym.observe bytes)}"
  printValues "original" src
  let p ← IO.ofExcept (PackageVersions.sourceSequence src text)
  IO.println s!"source policy {EagerPlaced.policy p}"
  let q := PackageVersions.qualifyPackageSequence src text EagerPlaced.policy
  IO.println s!"qualified {q.isOk}"
  match PackageVersions.runPackageSequence src text EagerPlaced.policy with
  | .ok r =>
    IO.FS.writeBinFile middle r.middle.toByteArray
    IO.FS.writeBinFile final r.output.toByteArray
    printValues "middle" (Buffer.ofByteArray (← IO.FS.readBinFile middle))
    printValues "removed" (Buffer.ofByteArray (← IO.FS.readBinFile final))
  | .error msg =>
    IO.println s!"refused {msg}"
    let old ← IO.ofExcept (PackageVersions.runPackageSequence src text)
    printValues "weaker-middle" old.middle
    printValues "weaker-removed" old.output
