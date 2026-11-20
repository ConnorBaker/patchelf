import Collect
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.PathVersionNeeds
private def score (src : ByteArray) (v : View)
    (f : ByteArray → View → Except String (List (List Demand))) : IO (Nat × Nat) := do
  let begin ← IO.monoNanosNow
  let result := f src v
  let n ← IO.ofExcept (result.map List.length)
  return (n, (← IO.monoNanosNow)-begin)
def main (args : List String) : IO Unit := do
  let real ← IO.FS.readBinFile (args.headD "/usr/bin/true")
  let v ← IO.ofExcept (view real)
  for (method,f) in [("old",sections),("new",sectionsFast)] do
    IO.println (method, "native-source", ← score real v f)
  for count in [1,512,2048,8192] do
    let s : Span := ⟨0,0⟩
    let pool : Section := ⟨0,3,s,0,0⟩
    let need : Section := ⟨0,0x6ffffffe,s,0,0⟩
    let v := { v with sections := #[pool] ++ Array.replicate count need }
    for (method,f) in [("old",sections),("new",sectionsFast)] do
      IO.println (method, count, ← score ByteArray.empty v f)
