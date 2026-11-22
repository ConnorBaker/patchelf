import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
def main (args : List String) : IO Unit := do
  for file in args do
    let data ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource data) | throw (IO.userError "absent")
    let raw := "ab".toUTF8
    let summary := (PathOccurrences.goal data s raw false).map fun m => (m.linked.size, m.worlds.length)
    IO.println s!"{file}: parsed={(parse data).isOk}, multi={PathOccurrences.multiple s}, linked={s.linked.size}, goal={repr summary}"
