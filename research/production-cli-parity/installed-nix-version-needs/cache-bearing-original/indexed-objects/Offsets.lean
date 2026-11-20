import CacheObjectAcquire
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases MappedPathSet VersionSupport CacheObject
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "input required")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "original cache deletion")
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "original roles")
  let u ← IO.ofExcept (candidate src a.x.val s a.v)
  let one ← IO.ofExcept (licensedCell src a.x.val)
  let os ← IO.ofExcept (locations src a.x.val a.valid a.n s u one)
  IO.println s!"declared={os.objects.length} metadata={((a.x.val.filter fun w => (tables a.v).any (·.overlaps w.1)).length)}/{a.x.val.length}"
  for ((_,rr),(_,qq)) in s.worlds.zip u.worlds do
    for (r,q) in rr.zip qq do
      let addr ← IO.ofExcept (dynamicValue r.rows 6 "duplicate DT_SYMTAB" "missing DT_SYMTAB")
      let count := r.symbols.foldl (fun n names => max n names.size) 0
      let _ ← IO.ofExcept (fileOrigin src a.x.val s.view u.view r.layers q.layers addr (count*s.view.format.symbol.size) one)
      let actual ← IO.ofExcept (runtimeObjects src s r)
      for obj in os.objects ++ actual do
        let _ ← IO.ofExcept (payload src a.x.val s.view u.view r.layers q.layers obj.memory one)
      IO.println s!"symbols={count} declared={os.objects.length} mapped={actual.length}"
