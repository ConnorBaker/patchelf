import SourceAcquisition
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "source cache plan refused")
  let some old ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source names inactive")
  let t ← IO.ofExcept (CacheRoles.acquireSource a)
  IO.println s!"sourceOnlyAcquisition=true symbols={t.val.symbols.map Array.size} linked={t.val.linked.size} worlds={t.val.worlds.length} sameMeaning={old.meaning==t.val.meaning} samePolicies={MappedPathSet.policies old==MappedPathSet.policies t.val}"
