import VersionEnrollment
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "cache-free CLI")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source role")
  let some (_,r::_) := s.worlds.head? | throw (IO.userError "no original runtime role")
  let base ← IO.ofExcept (dynamicValue r.rows 0x6ffffff0 "ambiguous VERSYM" "no VERSYM")
  let span ← IO.ofExcept (s.view.runtimeOrigin (some r.layers) src (base+2) 2)
  unless (span.bytes src).data == #[2,0] do throw (IO.userError "unexpected original halfword")
  for n in [2,3] do
    let ws : Words := [(⟨span.pos,1⟩,⟨#[n]⟩)]
    let cell ← IO.ofExcept (VersionSupport.licensedCell src ws)
    let result := CacheVersions.enrollRole src ws s s cell r r
    match result with
    | .error msg => IO.println s!"first-import-version-low={n} refused={msg}"
    | .ok p => IO.println s!"first-import-version-low={n} admitted={p.bindings.size}"
