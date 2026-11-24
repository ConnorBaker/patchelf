import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

open Editor
open Editor.Dynamic
open Header (emit)
open private image Image Image.pool Image.references Image.editReads pathRetirement assign retainIndices place from Editor.Dynamic

private def diagnose (src target : ByteArray) : Except String String := do
  let request := setSearchPath false target
  let v ← image src
  let refs ← Image.references v src
  let reads ← Image.editReads v src refs request
  let clean ← pathRetirement v src reads.2 refs request false
  let (pool,indices) ← assign (Header.format src) (emit (Image.pool v) clean) refs request false
  let indices ← retainIndices src pool reads.2 refs request false indices
  let outcome := match place v src pool none (some reads) false with
    | .error reason => "refused: " ++ reason
    | .ok writes => s!"returned {writes.length} writes"
  return s!"{refs.length} source names, {indices.length} index writes, pool {(Image.pool v).size} -> {pool.size}, placement {outcome}"

def main (args : List String) : IO Unit := do
  let [input,target] := args | throw (IO.userError "usage: Stage.lean INPUT TARGET-FILE")
  match diagnose (← IO.FS.readBinFile input) (← IO.FS.readBinFile target) with
  | .error reason => throw (IO.userError reason)
  | .ok note => IO.println note
