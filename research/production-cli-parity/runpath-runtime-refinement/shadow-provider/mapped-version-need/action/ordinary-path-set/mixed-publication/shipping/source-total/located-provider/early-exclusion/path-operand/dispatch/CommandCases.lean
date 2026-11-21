import OriginalCommand
open Patchelf.Elf ClassView MappedRequirements StoredNeeded VersionReference
private def inspect (src out path old name : ByteArray) : Except String (Bool × Bool × Bool × Bool) := do
  let some s ← elect src | throw "missing original"
  let some t ← elect out | throw "missing target"
  let ps := [(old,name)]
  let nine := (checkPathStringRoles src out (some (29,path)) ps pathStringTag).isOk
  let versions := meaning (t.roles.map (·.requirements)) [] == meaning (s.roles.map (·.requirements)) ps
  return (nine,versions,s.objectData == t.objectData,(rolesMeaning s.view.format s.roles ps == rolesMeaning t.view.format t.roles []))
private def runCase (args : List String) : IO Unit := do
  let file::dst::path::old::newName::[] := args | throw (IO.userError "source destination path old new")
  let src ← IO.FS.readBinFile file
  match MixedStorage.fromOriginal src path.toUTF8 old.toUTF8 newName.toUTF8 with
  | .ok pos => IO.println (if pos.val then "earlier" else "changed")
  | .error why => IO.println ("declined: "++why)
  if (← System.FilePath.pathExists dst) then
    let b ← IO.FS.readBinFile dst
    IO.println (repr (inspect src b path.toUTF8 old.toUTF8 newName.toUTF8))
#eval show IO Unit from do
  let options ← IO.getEnv "MIXED_CASE"
  let some line := options | throw (IO.userError "set MIXED_CASE to tab-separated source destination path old new")
  runCase (line.splitOn "\t")
