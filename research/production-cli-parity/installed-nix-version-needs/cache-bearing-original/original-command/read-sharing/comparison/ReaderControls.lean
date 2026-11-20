import ExactCommand
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
private def verdict (r : Except String α) : String := match r with | .ok _ => "ok" | .error e => "error: " ++ e
private def inspect (b : ByteArray) : Except String (String × String × String) := do
  let ⟨v,root⟩ ← marked (view b)
  let lic : Licensed b [] [] := by simp [Licensed]
  return (verdict (Relocations.observedOriginal b [] v v root root lic),
          verdict (Relocations.observedPair b [] v v root root lic),
          verdict (relocationViews b View.i386ProgramRoles DirectRelocations.sample))
def main (paths : List String) : IO Unit := do
  for p in paths do
    let b ← IO.FS.readBinFile p
    match inspect b with
    | .error e => IO.println (p ++ " | view error: " ++ e)
    | .ok (a,c,raw) =>
      unless a == c do throw (IO.userError "old/new qualification differs")
      IO.println (p ++ " | " ++ a ++ " | " ++ c ++ " | actual " ++ raw)
