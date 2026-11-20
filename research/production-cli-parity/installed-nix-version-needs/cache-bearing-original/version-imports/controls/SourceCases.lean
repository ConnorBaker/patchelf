import SourceVersionReadings
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one original cached file")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "original cache resources refused")
  let p ← IO.ofExcept (CacheVersions.acquire a)
  IO.println s!"sections={a.old.sections.size}->{a.v.sections.size} linkedGroups={p.versions.demand.1.length}"
  for ((page,parents),(_,bindings)) in p.versions.demand.2.zip p.versions.imports do
    IO.println s!"page={page} parentCounts={parents.map List.length} importCounts={bindings.map Array.size}"
