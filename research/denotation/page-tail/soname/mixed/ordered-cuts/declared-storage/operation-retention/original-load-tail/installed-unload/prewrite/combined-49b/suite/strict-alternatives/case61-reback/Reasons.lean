import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
    let e := pe.elf
    let reads := (pathProgramReads src e).map fun r =>
      (r.index,r.header.type == Layout.PhType.PT_DYNAMIC,r.role == .opaque)
    IO.println s!"{path}: {repr reads}; roles={repr ((pathNameSource src).map (·.isSome))}; cache={repr ((ResolutionCache.prepareEdit src e).map fun _ => ())}"
