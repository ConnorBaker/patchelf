import SourceFile
import Slot
open Editor Header Dynamic
open private Image Image.pool from Editor.Dynamic

def compareSource (root : String) : IO Unit := do
  let [_,old,new,_,_,_,_,_] := (← IO.FS.readFile (root++"/args")).splitOn "\n" | throw (IO.userError "arguments")
  for file in ["original.so","mid.so"] do
    let src ← IO.FS.readBinFile (root++"/"++file)
    let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
    let prediction ← IO.ofExcept (Resident.prediction src req)
    let p ← IO.ofExcept (prepareNames src req false)
    let some ticket := Wheel.ticket src old.toUTF8 new.toUTF8 | throw (IO.userError "ticket")
    let actual ← IO.ofExcept (edit src req)
    let ⟨resident,assignments⟩ := ticket.val
    unless emit src assignments == actual do throw (IO.userError "ordinary output differs")
    if resident then
      unless prediction == p.indices && prediction == assignments do throw (IO.userError "resident prediction")
    else
      unless prediction.isEmpty && p.indices.length == 2 && assignments.length > 2 do throw (IO.userError "growth prediction")
    let publication := Resident.certifiedWrites src old new
    if let some saved := publication then
      unless saved.val == assignments do throw (IO.userError "file output")
    IO.println s!"{root.splitOn "/" |>.getLast!}/{file} source-pool={p.v |> Image.pool |>.size} wanted-pool={p.pool.size} prior-index-writes={prediction.length} actual-index-writes={p.indices.length} published-writes={assignments.length} public-REPLACE={publication.isSome}"
