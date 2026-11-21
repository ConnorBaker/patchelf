import TargetSupport
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
def main (args : List String) : IO Unit := do
  let [mode,path,output] := args | throw (IO.userError "MODE FILE OUTPUT")
  let src ← IO.FS.readBinFile path
  let raw := if mode=="nul" then "$ORIGIN".toUTF8.push 0 ++ "private".toUTF8 else "$ORIGIN/../lib".toUTF8
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "absent source")
  let result := moveRawPool src s raw true
  if mode=="refuse" then
    let .error why := Staged.construct src raw true | throw (IO.userError "source qualifier accepted")
    let .error actual := result | throw (IO.userError "actual writer succeeded")
    IO.println s!"refused {why} / {actual}"
    return
  let out ← IO.ofExcept result
  if mode=="gate" then
    let q ← IO.ofExcept (Staged.toCleanup src raw)
    let some target ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing target")
    unless q.val==out && supported s true && supported target true do throw (IO.userError "mover or support differs")
    let cleaned ← IO.ofExcept (cleanup src s out (moved := true))
    IO.FS.writeBinFile (output++".clean") cleaned
    IO.println s!"raw and cleanup entry certified, {out.size} bytes"
  else
    let predicted ← IO.ofExcept (Staged.construct src raw true)
    unless out==predicted.val do throw (IO.userError "full output differs")
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing target")
    IO.println s!"raw certified, {out.size} bytes; cleanup supports {supported s true}/{supported t true}"
  IO.FS.writeBinFile output out
