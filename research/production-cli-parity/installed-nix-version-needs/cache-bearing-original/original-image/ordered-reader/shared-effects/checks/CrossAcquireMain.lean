import CrossAcquire
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
open Patchelf.Research Soname

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "source cache plan refused")
  let r ← IO.ofExcept (CacheRoles.crossSource a)
  IO.println s!"sourceLinked={r.before.linked.size}; cleanLinked={r.after.linked.size}; sourceWorlds={r.before.worlds.length}; cleanWorlds={r.after.worlds.length}; meaningDerived={r.before.meaning == r.after.meaning}; policiesDerived={MappedPathSet.policies r.before == MappedPathSet.policies r.after}"
