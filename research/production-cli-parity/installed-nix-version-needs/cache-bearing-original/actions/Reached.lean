import CachedActions
open Patchelf Patchelf.Elf Patchelf.Elf.ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [file,arg,expected,dest] := args | throw (IO.userError "input, request, public comparison, stage output")
  let full ← IO.FS.readBinFile file
  let request ← IO.FS.readBinFile arg
  let original ← IO.ofExcept ((parse full).mapError reprStr)
  let parts := FileTrailer.split full original.elf
  let some act := actionFacts parts.body request original dest #[file] | throw (IO.userError "unqualified state transition")
  let out := StoredNeeded.emit (StoredNeeded.emit parts.body act.a.x.val) act.f.plan.words
  let next := act.f.validation.pe
  let groups := ResolutionCache.Projection.kept act.a.after
  IO.FS.writeBinFile dest out
  let known ← IO.FS.readBinFile expected
  IO.println s!"reached={out.size} full={full.size} matchesPublishedPrefix={out == known.extract 0 out.size} survivingNotes={groups.length} sections={next.elf.sections.size}"
