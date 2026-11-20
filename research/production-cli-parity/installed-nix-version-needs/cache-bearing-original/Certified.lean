import PhysicalOwners
import Patchelf.CLI
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Projection ResolutionCache.Phases

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let e ← IO.ofExcept ((parse src).mapError reprStr)
    let some ready := sourceReady src e.elf | throw (IO.userError s!"unqualified {file}")
    let as ← IO.ofExcept (runtimeNoteAreas ready.old src.size (fun i => ready.old.format.field src ready.old.format.program (ready.old.phBase i)))
    let r := routes as ready.g
    IO.println s!"{file} owner={ready.n} ranges={ready.x.val.length} original→surviving NOTE ordinals={r.map (fun (a,j) => (a.segment,j,a.area.pos,a.area.len))} groups={ready.after.toList.map List.length}"
