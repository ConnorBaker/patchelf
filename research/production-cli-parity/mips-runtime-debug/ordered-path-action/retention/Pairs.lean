import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  for path in args.tail do
    let dst ← IO.FS.readBinFile path
    let x := do
      let versions ← mipsPathVersions src
      let objects ← mipsPathObjects src
      let freshVersions ← mipsPathVersions dst
      let freshObjects ← mipsPathObjects dst
      pure (versions == freshVersions, objects == freshObjects)
    IO.println (path,repr x)
