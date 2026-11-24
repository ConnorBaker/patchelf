import SourceFile
open Editor Header in
#eval show IO Unit from do
  let some dir ← IO.getEnv "CONTROL_DIR" | throw (IO.userError "missing controls")
  let name ← IO.FS.readFile (dir++"/new")
  for mode in ["grown","short"] do
    let src ← IO.FS.readBinFile (dir++"/"++mode++".so")
    let actual ← IO.FS.readBinFile (dir++"/"++mode++"-out.so")
    let some p := OrderedNames.file src "libfirst.so" name | throw (IO.userError (mode++" source refused"))
    let out := Header.emit src p.val
    unless out == actual do throw (IO.userError (mode++" output disagrees"))
    IO.println s!"{mode} {src.size} -> {out.size} {p.val.map (fun (p,b) => (p,b.size))}"

open Wheel Editor.Header
example : ((View.schedule (([65]:List UInt8).toByteArray) [(8,([66,67]:List UInt8).toByteArray),
    (2,([68]:List UInt8).toByteArray)]).read 0 12) = ([65,66,68]:List UInt8).toByteArray := by decide +kernel
