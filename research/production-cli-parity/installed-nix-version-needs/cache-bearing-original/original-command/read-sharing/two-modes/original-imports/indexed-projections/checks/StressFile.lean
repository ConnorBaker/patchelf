import FrozenNames
import NonTailNames
import CrossVersionSections
open Patchelf.Elf ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [mode,file] := args | throw (IO.userError "expected mode and ELF file")
  let b ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view b)
  let n := (v.sections.filter (·.kind == 0x6ffffffe)).size
  IO.println s!"sections={v.sections.size} selected={n}"
  let result := if mode == "old" then do
      let _ ← FrozenRoots.keepSourceSections b [] v v (by simp [Licensed])
      PathVersionNeeds.sections b v
    else if mode == "non-tail" then do
      let shared ← NonTailRoots.sectionResult b [] v v (by simp [Licensed])
      shared.val
    else do
      let shared ← CacheRoles.sectionResult b [] v v (by simp [Licensed])
      shared.val
  let roots ← IO.ofExcept result
  unless roots.length == n do throw (IO.userError "truncated root list")
  IO.println roots.length
