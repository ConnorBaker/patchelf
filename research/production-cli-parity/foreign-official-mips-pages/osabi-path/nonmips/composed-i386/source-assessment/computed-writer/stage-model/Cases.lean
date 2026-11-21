import StageModel
open Patchelf Elf ClassView StoredNeeded PoolAppend I386Image

private def test (src raw : ByteArray) (tag page : Nat) : Except String (Nat × ByteArray × Bool) := do
  let o ← original src raw
  let q ← o.prepare tag page
  let x ← q.observe o
  let (_,out) ← o.literalStage page q.tab q.sizeRow o.ids.size tag
  let v ← view out
  let w := x.geometry
  let actual ← v.mappedRefs out w.pages w.origin
  let direct ← insertDynamicString src raw tag false none page false
  let _ ← retainRuntimeRelocations src out
  let goal := q.refs.push (tag,raw)
  return (x.refs.size,out,actual == goal && goal == x.refs && out == direct)

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args.head!
  for tag in [15,29] do
    match test src "$ORIGIN/libs".toUTF8 tag 4096 with
    | .ok (n,out,true) =>
      unless out.size==11424 do throw (IO.userError "unexpected realized length")
      IO.FS.writeBinFile (args.head!++"."++toString tag) out
      IO.println s!"{tag} {n} refs, 11424 actual bytes, two mapped roles, REL+JMPREL"
    | .error e => throw (IO.userError e)
    | _ => throw (IO.userError "actual path or bytes differ")
    match test src "$ORIGIN/libs".toUTF8 tag 8192 with
    | .error e => IO.println s!"{tag} rejects8192 {e}"
    | _ => throw (IO.userError "expected rounded LOAD collision")
