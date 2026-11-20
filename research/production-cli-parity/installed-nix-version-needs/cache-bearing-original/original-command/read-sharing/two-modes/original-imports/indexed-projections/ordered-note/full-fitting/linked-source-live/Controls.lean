import BodyLive
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles CacheFitImage
private theorem emptyLicense (src : ByteArray) : Licensed src [] [] := by simp [Licensed]
private def noWrites (src : ByteArray) : Except String (Nat × Nat) := do
  let v ← view src
  let q ← linkedVersionSpans src [] v (emptyLicense src)
  return ((roots v (countAt v src)).length,q.val.flatten.flatten.length)
private def controls (src : ByteArray) : Except String (Nat × Nat × Bool × Bool × Bool) := do
  let .ok pe := parse src | throw "original parse"
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "sourceReady"
  let role ← acquireSource a
  let q ← linkedVersionSpans body a.x.val role.val.view a.valid
  let v ← view body
  let some i := v.sections.findIdx? (fun s => s.kind == 0x6ffffffe) | throw "missing VERNEED"
  let z ← v.format.put body v.format.sectionTable (v.shBase i) .info 0
  let mz ← v.format.put z v.format.sectionTable (v.shBase i) .link v.sections.size
  let m ← v.format.put body v.format.sectionTable (v.shBase i) .link v.sections.size
  let zero := (noWrites z).isOk
  let missingZero := (noWrites mz).isOk
  let missing := (noWrites m).isOk
  unless zero && !missingZero && !missing do throw "count-zero/missing-link distinction"
  return ((roots role.val.view (fun j => ResolutionCache.Projection.field body a.x.val
    role.val.view.format role.val.view.format.sectionTable (role.val.view.shBase j) .info)).length,
    q.val.flatten.flatten.length,zero,missingZero,missing)
def main (args : List String) : IO Unit := do
  for path in args do
    let result ← IO.ofExcept (controls (← IO.FS.readBinFile path))
    IO.println (repr result)
