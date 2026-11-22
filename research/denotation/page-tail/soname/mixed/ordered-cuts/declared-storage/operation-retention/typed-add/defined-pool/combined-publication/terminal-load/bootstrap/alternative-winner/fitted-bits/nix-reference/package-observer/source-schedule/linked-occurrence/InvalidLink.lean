import OccurrenceAt
open Patchelf Elf ClassView SourceWindow
#eval show IO Unit from do
  if let some path ← IO.getEnv "PATCHELF_LINK_SOURCE" then
    let src ← IO.FS.readBinFile path
    let ordinal := ((← IO.getEnv "PATCHELF_LINK_ROW").getD "1").toNat!
    let name := LinkedName.read 2 ordinal src
    let v ← IO.ofExcept (view src)
    let some table := v.sections[2]? | throw (IO.userError "absent DYNSYM")
    let some pool := v.sections[table.link]? | throw (IO.userError "absent linked string pool")
    let names ← IO.ofExcept (StoredRunpath.names v.format (table.file.bytes src) (pool.file.bytes src))
    if names[ordinal]?.join != name then throw (IO.userError "enrolled row differs from original table")
    IO.println s!"linked={repr (name >>= String.fromUTF8?)}"
