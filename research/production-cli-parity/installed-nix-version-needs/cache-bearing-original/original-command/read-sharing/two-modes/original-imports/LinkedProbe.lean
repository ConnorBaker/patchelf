import FinalVersions
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheVersions VersionSupport
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original cached executable")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let some i := v.sections.findIdx? (·.kind == 0x6ffffffe) | throw (IO.userError "no linked VERNEED")
  let off := v.shBase i + 40
  for (label,bs) in [("valid",src),("missing-linked-pool",src.set! off 255)] do
    let some s ← IO.ofExcept (pathNameSource bs) | throw (IO.userError "path roots unavailable")
    let ok : Licensed bs [] [] := by simp [Licensed]
    let geometry := CacheRoles.keepSourceSections bs [] s.view s.view ok
    let old := sections bs s.view
    let cert := certifyWords bs [] ok s s
    let status {α} (q : Except String α) := match q with | .ok _ => "ok" | .error msg => "error " ++ msg
    IO.println s!"{label} sh_link@{off}={bs[off]!} physical=true equal-reader-frame={status geometry} declarations={status old} version-certificate={status cert}"
