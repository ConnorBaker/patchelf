import Patchelf.Elf.PathRoleRequest
import Patchelf.Elf.MappedRequirements

open Patchelf.Elf ClassView MappedRequirements

private def readings (src dst : ByteArray) : Except String Nat := do
  let names := [("libchoice.so".toUTF8, "VER_2".toUTF8)]
  let v ← view src
  need ((v.i386Pages src).isSome) "missing i386 page reader"
  checkSetStringRoles src dst "$ORIGIN/a".toUTF8 29 names
  let some old ← elect src | throw "missing original mapped source"
  let some fresh ← elect dst | throw "missing emitted mapped source"
  need (!old.roles.isEmpty && old.objectData == fresh.objectData) "object reads differ"
  need (rolesMeaning old.view.format old.roles names == rolesMeaning fresh.view.format fresh.roles [])
    "version requirements, definitions, exports or bindings differ"
  return old.roles.length

#eval show IO Unit from do
  let files := ((← IO.getEnv "PATH_STORAGE_CASES").getD "").splitOn "\n"
  for base in files do
    let src ← IO.FS.readBinFile (base ++ ".src")
    let dst ← IO.FS.readBinFile (base ++ ".out")
    let count ← IO.ofExcept (readings src dst)
    IO.println s!"{System.FilePath.mk base |>.fileName}: {count} mapped roles"
