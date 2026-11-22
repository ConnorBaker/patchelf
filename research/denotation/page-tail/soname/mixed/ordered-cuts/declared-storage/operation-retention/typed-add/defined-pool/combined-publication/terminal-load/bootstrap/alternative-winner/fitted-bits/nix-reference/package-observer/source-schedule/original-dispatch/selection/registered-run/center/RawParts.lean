import Apply
open Patchelf Elf ClassView SourceWindow
/-- Addresses with an actual 31-byte prefix have exactly one possible beginning. -/
theorem center_iff {va start : Nat} : windowStart va = .ok start ↔ start + 31 = va := by
  by_cases h : 31 ≤ va <;> simp [windowStart, h] <;> omega

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "libz")
  let src ← IO.FS.readBinFile file
  let (v,ls) ← IO.ofExcept (mapped src)
  let origin ← IO.ofExcept (v.runtimeOrigin (some ls) src (0-31) 63)
  let actual ← IO.ofExcept (v.runtimeBytes (some ls) src 0 63)
  IO.println (reprStr (origin.pos,origin.len,origin.within src.size,actual[31]?,reading 0 255 src |>.isOk))
