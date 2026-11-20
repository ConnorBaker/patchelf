import EmptyObjectLocations
open Patchelf.Elf.ClassView
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "objshadow"
  let v ← IO.ofExcept (view src)
  let objs ← IO.ofExcept (objectLocations v src)
  IO.println s!"actual source declared objects: {objs.length}"
  match VersionWord.Joint.noObjects v src [] with
  | .error e => IO.println e
  | .ok _ => throw (IO.userError "source unexpectedly admitted as object-free")
