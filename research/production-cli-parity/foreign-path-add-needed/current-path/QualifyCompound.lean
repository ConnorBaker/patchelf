import EqualPath
open Patchelf.CLI.ForeignCompound Patchelf.Elf.ClassView Patchelf.Research.RawNeeded
def main (args : List String) : IO Unit := do
  let [source, path, name, target] := args | throw (IO.userError "expected source path name target")
  let src ← IO.FS.readBinFile source
  let _ ← IO.ofExcept (qualify src path.toUTF8)
  let s ← IO.ofExcept (qualifyStored src name.toUTF8)
  IO.ofExcept (checkPathRoleRequest s.effect.before s.effect.before (some (15,path.toUTF8)) [])
  let predicted := Patchelf.Elf.StoredNeeded.emit src s.words
  let actual ← IO.FS.readBinFile target
  unless actual == predicted do throw (IO.userError "published bytes differ from computed source assignments")
  IO.println s!"{s.words.length} assignments, {s.effect.before.length} roles, {predicted.size} bytes"
