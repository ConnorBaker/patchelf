import SourceTailBridge
open ElfDenotation Growth NameOnly.RuntimeCore

def main (args : List String) : IO Unit := do
  let [sourceName,targetName,offsetText] := args | throw (IO.userError "SOURCE TARGET TABLE_OFFSET")
  let some offset := offsetText.toNat? | throw (IO.userError "invalid offset")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile sourceName)
  let target := Buffer.ofByteArray (← IO.FS.readBinFile targetName)
  let .ok before := DirectBoundary.readBoundary src | throw (IO.userError "source Boundary")
  let rows := dynamicPrefix target before.image.order offset (before.image.layout.program.fileSize.val/16)
  let .ok actual := rows | throw (IO.userError "declared tail read failed")
  let words (rs : List NameOnly.RuntimeCore.Dynamic) := rs.map fun r => (r.1.val,r.2.1.val)
  unless words actual == words before.image.dynamic.rows.tail do throw (IO.userError "calculated tail differs")
  match DirectBoundary.readBoundary target with
  | .error e => IO.println ("tail equal; Boundary refused: " ++ e)
  | .ok after => IO.println ("tail equal; Boundary selected file offset " ++ toString after.image.layout.program.offset.val)
