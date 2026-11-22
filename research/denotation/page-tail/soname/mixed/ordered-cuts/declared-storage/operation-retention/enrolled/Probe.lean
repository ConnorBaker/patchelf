import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI
private def rows (b : ByteArray) := do (← view b).stringRoles b
def main (args : List String) : IO Unit := do
  let src :: files := args | throw (IO.userError "source and targets")
  let b ← IO.FS.readBinFile src
  let name := "$ORIGIN/../lib/long-directory-name".toUTF8
  let a : FlagArgs := {values:=[("--add-needed",.inr name)]}
  let r ← IO.ofExcept (rows b)
  let some orig ← IO.ofExcept (pathNameSource b) | throw (IO.userError "source role absent")
  let names := (addedDynamicStrings [name] #[]).map fun (tag,n) => (tag,some n)
  let goal := mapStrings (names ++ ·) orig.meaning
  for file in files do
    let t ← IO.FS.readBinFile file
    let objs := do retainObjectValues b t (← initialObjects b) (← initialObjects t)
    let expect := r.map (addedDynamicStrings [name])
    let observed := rows t
    let some target ← IO.ofExcept (pathNameSource t) | throw (IO.userError "target role absent")
    let sameNames := orig.meaning.symbols == target.meaning.symbols
    let (_,worlds) ← IO.ofExcept (initialObjectsAt t target)
    let value (q : ObjectValue) := (q.2.1,q.2.2.2.1,(q.2.2.2.2[0]?.bind (·[0]?)).getD 0)
    let values := worlds.map fun row => (row.1,row.2.map fun role => role.2.map value)
    let full := goal == target.meaning
    IO.println s!"{file} object({repr objs}) relocate({repr (retainRuntimeRelocations b t)}) combined({repr (retainChanged b t)}) fullRoleGoal={full} sameSymbolNames={sameNames} activated={repr values} sourceRoles={r.length} req={(observed.toOption==some expect)} valid={(validateBytes t).isOk} ordinary={(pathBytes a {} b t).toOption.any (fun q => q.1==t && q.2.isNone)} owned={(ownedSectionSymbols b).toOption==(ownedSectionSymbols t).toOption}"
