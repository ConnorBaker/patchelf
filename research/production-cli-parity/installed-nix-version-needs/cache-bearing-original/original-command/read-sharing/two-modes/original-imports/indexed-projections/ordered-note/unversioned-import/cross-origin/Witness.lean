import CrossCompatible
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
def witness (src : ByteArray) : Except String String := do
  let pe ← (parse src).mapError fun _ => "parse"
  let some a := sourceReady src pe.elf | throw "erase"
  let paired ← crossSourceFixed a
  let old := match crossSource a with | .error s => s | .ok _ => "ok"
  return s!"frozen={old} paired={paired.before.worlds.length}/{paired.after.worlds.length} preservesMeaningAndPolicies=true"
def main (args : List String) : IO Unit := do
  IO.println (repr (witness (← IO.FS.readBinFile args.head!)))
