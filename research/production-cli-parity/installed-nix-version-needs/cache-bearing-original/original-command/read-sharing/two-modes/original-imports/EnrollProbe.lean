import VersionEnrollment
open Patchelf.Elf ClassView PathVersionNeeds CacheVersions VersionSupport

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "pass original cache-bearing Nix executable")
  let src ← IO.FS.readBinFile path
  for (label,bs) in [("original",src),("used-zero",src.set! 8391504 0),
      ("used-nul",src.set! 8391504 6),("unused-zero",src.set! 8419464 0)] do
    let some s ← IO.ofExcept (pathNameSource bs) | throw (IO.userError "missing roles")
    let some (_,r::_) := s.worlds.head? | throw (IO.userError "missing original runtime origin")
    let cells ← IO.ofExcept (licensedCell bs [])
    let result := enrollRole bs [] s s cells r r
    let status := match result with | .ok _ => "enrolled" | .error msg => "error " ++ msg
    IO.println s!"{label} cellsNamed={CacheRoles.OriginNames r} uses={r.uses.size} {status}"
