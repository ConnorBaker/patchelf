import SourcePublication
open Editor Header
#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let d := root++"/"++tag
    let src ← IO.FS.readBinFile (d++"/original.so"); let mid ← IO.FS.readBinFile (d++"/mid.so")
    let expected ← IO.FS.readBinFile (d++"/seq.so")
    let path ← IO.FS.readFile (d++"/path"); let new ← IO.FS.readFile (d++"/new")
    let some a := Wheel.fromSource src "engine.so" "librelocanswer.so.1" new path | throw (IO.userError "source qualification declined")
    let some b := Wheel.construct src "engine.so" "librelocanswer.so.1" new path | throw (IO.userError "released qualification declined")
    unless a.firstWrites==b.firstWrites && a.secondWrites==b.secondWrites && emit src a.firstWrites == mid &&
        emit mid a.secondWrites == expected do throw (IO.userError "different actual publication")
    IO.println s!"{tag} source -> public mainBytes; released and source predict identical {a.firstWrites.length}+{a.secondWrites.length} writes and saved outputs"
