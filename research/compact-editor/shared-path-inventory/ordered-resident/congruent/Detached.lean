import Batteries.Tactic.OpenPrivate
import Editor.Dynamic
open Editor Header Dynamic
open private image moveTable Image.dynamic Image.dynamicObjects keepDynamicObjects from Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [mode,source,target] := args | throw <| IO.userError "expected move|compare source target"
  let b ← IO.FS.readBinFile source
  let v ← IO.ofExcept (image b)
  let out ← if mode == "move" then do
    let x ← IO.ofExcept (moveTable v b none id)
    IO.FS.writeBinFile target x
    pure x
  else IO.FS.readBinFile target
  let u ← IO.ofExcept (image out)
  let old ← IO.ofExcept (Image.dynamicObjects v b)
  let fresh ← IO.ofExcept (Image.dynamicObjects u out)
  IO.println s!"{(Image.dynamic v).file.pos} -> {(Image.dynamic u).file.pos}; entries {old.length} -> {fresh.length}; {repr (keepDynamicObjects v u b out)}"
