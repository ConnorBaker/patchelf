import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private Image Image.pool image place from Editor.Dynamic

def install (src : ByteArray) (index : Nat) (path : ByteArray) : Except String ByteArray := do
  let v ← image src
  let old := Image.pool v
  if index < old.size then throw "subscribed index falls inside the original pool"
  let pool := old ++ ⟨Array.replicate (index-old.size) 0⟩ ++ path.push 0
  return emit src (← place v src pool none)

def main (args : List String) : IO Unit := do
  let [src,encoded,path,out] := args | throw (IO.userError "expected source, index, path, output")
  let some index := encoded.toNat? | throw (IO.userError "invalid index")
  match install (← IO.FS.readBinFile src) index path.toUTF8 with
  | .ok bytes => IO.FS.writeBinFile out bytes
  | .error reason => throw (IO.userError reason)
