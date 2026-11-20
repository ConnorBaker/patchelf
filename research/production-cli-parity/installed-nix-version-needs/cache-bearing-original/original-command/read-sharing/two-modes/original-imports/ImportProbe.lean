import ImportTotal
open Patchelf.Elf ClassView PathVersionNeeds CacheVersions

private def status (result : Except String Imports) : String :=
  match result with
  | .ok bindings => s!"ok {bindings.size} ordered uses"
  | .error reason => s!"error {reason}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "pass original cache-bearing Nix executable")
  let src ← IO.FS.readBinFile path
  for (label,bs) in [("original", src), ("used-zero", src.set! 8391504 0),
      ("used-nul", src.set! 8391504 6), ("unused-zero", src.set! 8419464 0)] do
    let some s ← IO.ofExcept (pathNameSource bs) | throw (IO.userError "missing roles")
    let mut summary := []
    for (page,roles) in s.worlds do
      for r in roles do
        let ds ← IO.ofExcept (role bs s.view r)
        let obs := roleImports bs s.view r ds
        let names := selectedNames r
        let used := r.uses.any fun u => u.2.2 == 1
        let found := ((names[1]?.join).map (·.size))
        summary := (page,used,found,status obs)::summary
    IO.println s!"{label} {repr summary.reverse}"
