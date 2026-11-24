import WheelStage
open Editor Editor.Header Editor.Dynamic FileReading
open private Image Image.strtab Image.atPool image retainIndices place from Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [label, sourceFile, outputFile, target] := args | throw (IO.userError "expected label, original, edited, target")
  let src ← IO.FS.readBinFile sourceFile
  let out ← IO.FS.readBinFile outputFile
  let req := setSearchPath false target.toUTF8
  let a ← IO.ofExcept (nameAssignment src req false)
  let ix ← IO.ofExcept (retainIndices src a.pool a.support.2 a.rs req false a.tags)
  let mv ← IO.ofExcept (place a.v src a.pool none (some a.support) false)
  let mid := emit src (ix ++ Image.atPool a.v a.clean ++ mv)
  let old ← IO.ofExcept (observe src)
  let after ← IO.ofExcept (observe out)
  let wins ← IO.ofExcept (pathWindows src out req false)
  let fresh ← IO.ofExcept (image out)
  let oldPool := (Image.strtab a.v).file.pos
  let activePool := (Image.strtab fresh).file.pos
  let held := wins.all fun (x,y,z) => x == y && x == z
  let agrees := (← IO.ofExcept (edit src req none)) == out
  let accepted := (Wheel.withWrites src req fun _ _ _ _ _ _ => some ()).isSome
  let diff := (List.range (min mid.size out.size)).countP fun i => mid[i]! != out[i]!
  IO.println s!"{label} retired={a.clean.length} placementWrites={mv.length} differentCommonBytes={diff} sizes={src.size}/{mid.size}/{out.size} nameEquation={after == old.map req} pool={oldPool}/{activePool} storedPaths={held} sourceAccepts={accepted} ordinaryEqualsFile={agrees}"
