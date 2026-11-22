import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView

deriving instance Repr for LoadPages
deriving instance Repr for PathNameRole
deriving instance Repr for PathNameSource

def main (paths : List String) : IO Unit := do
  for path in paths do
    let input ← IO.FS.readBinFile path
    for policy in [ProgramTableUse.linuxMain, .glibcOpened, .both] do
      match pathNameSourceFor policy input with
      | .ok (some source) => IO.println (reprStr source)
      | _ => throw (IO.userError "expected installed libz to elect path roles")
