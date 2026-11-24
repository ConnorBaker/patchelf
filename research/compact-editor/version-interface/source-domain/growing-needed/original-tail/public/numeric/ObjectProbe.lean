import SourceStage
open Editor Header Dynamic
open private Image Image.dynamicObjects image from Editor.Dynamic
#print axioms Wheel.objectFrame
#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let d := root++"/"++tag
    let mid ← IO.FS.readBinFile (d++"/mid.so")
    let new ← IO.FS.readFile (d++"/new")
    let some ⟨ws,_⟩ := Wheel.sourceSecond mid "librelocanswer.so.1".toUTF8 new.toUTF8 | throw (IO.userError "source declined")
    for label in ["admit","change"] do
      let src ← IO.FS.readBinFile (d++"/"++label++".so")
      let out := emit src ws
      let .ok old := image src | throw (IO.userError "original parse")
      let .ok fresh := image out | throw (IO.userError "new parse")
      let .ok orig := Image.dynamicObjects old src | throw (IO.userError "original objects")
      let .ok done := Image.dynamicObjects fresh out | throw (IO.userError "new objects")
      let accepted := (Wheel.objectFrame src ws old fresh).isSome
      let stable := orig == done
      unless orig.length == 1 && accepted == (label == "admit") && stable == accepted do
        throw (IO.userError "unexpected qualification")
      IO.println s!"{tag} {label} old={repr (orig.map fun r => (r.1,r.2.1,r.2.2.data.toList))} emitted={repr (done.map fun r => (r.1,r.2.1,r.2.2.data.toList))} frame={accepted}"
