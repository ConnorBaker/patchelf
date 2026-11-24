import SourceFile
open Editor Editor.Header Editor.Dynamic Acquisition
open private image Image Image.strtab Image.operandQuery Image.objectValues geometryQuery from Editor.Dynamic
open private openDirectory from Editor.Header
private def showAreas (stage : String) (as : List Area) := do
  IO.println s!"{stage} {as.map fun (a : Area) => (a.pos,a.len)}"
#eval show IO Unit from do
  let some d ← IO.getEnv "CONTROL_DIR" | throw (IO.userError "missing controls")
  for mode in ["grown","short"] do
    for file in [mode,mode++"-out"] do
      let b ← IO.FS.readBinFile (d++"/"++file++".so")
      let p ← IO.ofExcept (readDirectory b)
      let v ← IO.ofExcept (image b)
      IO.println s!"{file} {b.size}"
      showAreas "directory" [⟨0,64⟩,p.1.1,p.2.1]
      showAreas "geometry" ((geometryQuery p).run.spans b)
      showAreas "linked-pool" [(Image.strtab v).file]
      showAreas "operands" ((Image.operandQuery v b.size).run.spans b)
      showAreas "objects" ((Image.objectValues v).run.spans b)
