import CrossAcquire
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
open Patchelf.Research Soname

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "source cache plan refused")
  let ⟨format⟩ ← IO.ofExcept (demand (a.v.format=a.old.format) "format")
  let old ← IO.ofExcept (phtWorlds a.old (fun i => a.old.format.field src a.old.format.program (a.old.phBase i)) .both)
  let fresh ← IO.ofExcept (CacheRoles.worlds src a.x.val a.v)
  for (label,changed) in [("permuted",fresh.reverse),("duplicated",fresh++fresh.take 1)] do
    match CacheRoles.crossWorlds src a.x.val a.valid a.old a.v old changed format with
    | .ok _ => throw (IO.userError s!"{label}: unexpected acceptance")
    | .error e => IO.println s!"{label}: {e}"
