import PrefixPublication
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd

def main (argv : List String) : IO Unit := do
  let [file, result] := argv | throw (IO.userError "expected original and candidate")
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile result
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original path roles")
  let some (.uniform derived) := addPathRequest? (PrefixAdd.args "x".toUTF8 "out" file) src e
    | throw (IO.userError "expected uniform ADD")
  let some text := derived.pathValue "--set-rpath" | throw (IO.userError "missing derived text")
  let ready := checkAppendReady src out e s (fun _ => text) text
  let v ← IO.ofExcept (view src)
  let decl ← IO.ofExcept (v.section src ".dynamic")
  let selected ← IO.ofExcept (active v src)
  let mut roots := #[]
  for (page,rs) in selected do
    for i in [:rs.length] do
      let w := ⟨decl.addr,decl.file.len⟩
      let before ← IO.ofExcept (observe src page i w)
      let after ← IO.ofExcept (observe out page i w)
      roots := roots.push (page,i,before == after)
  let areas ← IO.ofExcept (BootstrapPrefix.oldAreas src)
  let before ← IO.ofExcept (BootstrapPrefix.observed src areas)
  let after ← IO.ofExcept (BootstrapPrefix.observed out areas)
  let originalRoutes ← IO.ofExcept (BootstrapPrefix.routing src)
  let freshRoutes ← IO.ofExcept (BootstrapPrefix.routing out)
  IO.println (repr (ready,retainRuntimeRelocations src out))
  IO.println (repr (roots, before == after, originalRoutes == freshRoutes))
  IO.println (repr ((src[128]?.map UInt8.toNat,src[129]?.map UInt8.toNat),
    (out[128]?.map UInt8.toNat,out[129]?.map UInt8.toNat)))
