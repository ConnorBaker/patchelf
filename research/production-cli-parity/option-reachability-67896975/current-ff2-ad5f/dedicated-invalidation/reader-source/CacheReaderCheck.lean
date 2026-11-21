import CacheReaderLaw
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def main (args : List String) : IO UInt32 := do
  for path in args do
    let src ← IO.FS.readBinFile path
    match acquireCacheNoteSource src with
    | .error why => IO.println s!"{path}: refused {why}"
    | .ok s =>
      let result := ((scalar s.original.format s.kind).run (s.plan.val.output src)).map (·.1)
      IO.println s!"{path}: note={s.note.segment},kind={repr result}"
  return 0
