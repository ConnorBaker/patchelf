import SourcePublication
import OriginalImage
open Editor Header Dynamic
#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let d := root++"/"++tag; let old := "librelocanswer.so.1".toUTF8
    let new ← IO.FS.readFile (d++"/new"); let path ← IO.FS.readFile (d++"/path")
    for name in ["duplicate","unrelated"] do
      let src ← IO.FS.readBinFile (d++"/"++name++".so")
      let some ⟨(ws,_),_⟩ := TableTransport.originalImage src old new.toUTF8 | throw (IO.userError "linked reader lost unrelated names")
      let predicted := TableTransport.retainedFrom src old new.toUTF8 ws path.toUTF8
      let actual := printPath? (emit src ws)
      unless predicted.isSome == (name == "unrelated") &&
        (actual.toOption == some (some path.toUTF8)) == (name == "unrelated") do throw (IO.userError "missing independent named reader")
      IO.println s!"{tag}/{name}: source geometry passed, source named={predicted.isSome}, real named returns requested RPATH={actual.toOption == some (some path.toUTF8)}"
