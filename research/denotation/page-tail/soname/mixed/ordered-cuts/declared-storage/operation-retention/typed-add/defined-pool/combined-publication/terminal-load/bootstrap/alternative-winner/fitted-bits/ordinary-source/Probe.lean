import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI MappedPathSet
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    let pe ← IO.ofExcept ((parse b).mapError reprStr)
    let some roles ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing roles")
    IO.println s!"{f} body={(FileTrailer.split b pe.elf).body.size} total={b.size} noProgram={(pathProgramReads b pe.elf).isEmpty} support={supported roles} bounded={bounded roles} verneed={pe.elf.verneedIdx} cache={(ResolutionCache.cacheOwner b pe.elf).toOption == some none}"
