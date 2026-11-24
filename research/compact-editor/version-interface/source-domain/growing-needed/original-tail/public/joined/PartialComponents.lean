import OriginalImage
import NamedGrowth
open Editor Header Dynamic
open private Image Image.pool Image.dynamicObjects Image.references Image.names image readings from Editor.Dynamic
#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for tag in ["default-fresh","single-fresh"] do
    let d := root++"/"++tag; let src ← IO.FS.readBinFile (d++"/mid.so")
    let old := "librelocanswer.so.1".toUTF8; let new := (← IO.FS.readFile (d++"/new")).toUTF8
    let path := (← IO.FS.readFile (d++"/path")).toUTF8
    let some ⟨(ws,g),_⟩ := TableTransport.originalImage src old new | throw (IO.userError "original qualification")
    let v ← IO.ofExcept (image src); let orig ← IO.ofExcept (Image.dynamicObjects v src)
    let badWrites := ws.filter (fun w => w.2.size != 4)
    let out := emit src badWrites
    let bad ← IO.ofExcept (image out)
    let objects ← IO.ofExcept (Image.dynamicObjects bad out); let obs ← IO.ofExcept (observe out)
    let present (role : Role) (name : ByteArray) := obs.contains (role,name)
    let named := TableTransport.retainedFrom src old new badWrites path
    unless badWrites.length+1 == ws.length && (Image.pool bad) == (Image.pool g) && named.isSome &&
      present (.dynamic 1) new && present .versionFile old && !present .versionFile new && orig == objects do throw (IO.userError "mixed physical roots not distinguished")
    IO.println s!"{tag}: omitted single elected 4-byte provider word from {ws.length} writes; original object count {orig.length}, final count {objects.length}, named RPATH certified, NEEDED=new/VERNEED.file=old"
