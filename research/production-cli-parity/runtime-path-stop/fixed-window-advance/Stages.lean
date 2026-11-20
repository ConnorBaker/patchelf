import Patchelf.Elf.PathDynamicAdvance
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let a ← IO.ofExcept (advanceFamily src)
    let mut starts := #[]
    for k in [1:a.lastStart+1] do
      let some (words,reads) := a.demands k | continue
      let license := decide (StoredNeeded.Licensed src words reads)
      let checked := if license then
        match a.confirm k (StoredNeeded.emit src words) with
        | .ok _ => "ok"
        | .error e => e
      else "source conflict"
      starts := starts.push (k,words.length,reads.length,checked)
    IO.println s!"{file} {a.lastStart} {repr starts}"
