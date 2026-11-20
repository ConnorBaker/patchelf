import CachedWitness

open Patchelf.Research.NeededPublic

/- Record an intermediate from the same admission used by the caller. -/
#eval do
  let input := "input.elf"
  let old := "old"
  let new := "new"
  let intermediate := "intermediate"
  let src ← IO.FS.readBinFile input
  let x ← IO.FS.readBinFile old
  let y ← IO.FS.readBinFile new
  let c ← IO.ofExcept (checkStages src x y)
  IO.FS.writeBinFile intermediate c.mid
  IO.println (repr (c.idx, c.plan.owners.length, c.plan.versions.length))
