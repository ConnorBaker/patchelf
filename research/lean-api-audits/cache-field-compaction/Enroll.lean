import SourceRow
open Patchelf.Elf Patchelf.Elf.ResolutionCache
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let .ok p := parse src | throw <| IO.userError "parse"
    let .ok (some (note,_)) := cacheOwner src p.elf | throw <| IO.userError "owner"
    let admitted := (List.range p.elf.sections.size).filter fun i => decide (sourceField p.elf src note i)
    IO.println s!"{file} cache={note} source rows={admitted}"
