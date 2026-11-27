import ElfTheory.FirstPathPublication

open ElfTheory Editor.Header

/-- Save each successful public/explicit-subscriber output for an exact comparison
    between two built revisions. Print refusals as well as successful output sizes. -/
def main (args : List String) : IO Unit := do
  let [fixtures,output] := args | throw <| IO.userError "expected upstream no-rpath-prebuild and output directories"
  let originals := (← System.FilePath.readDir fixtures).qsort (·.fileName < ·.fileName)
  for ent in originals do
    unless ent.fileName.startsWith "no-rpath-" do continue
    let src ← IO.FS.readBinFile ent.path
    let name := "/foo".toUTF8
    let save (label : String) (maybe : Option ByteArray) := do
      if let some bytes := maybe then IO.FS.writeBinFile ((System.FilePath.mk output)/(ent.fileName ++ label)) bytes
      IO.println s!"{ent.fileName} {label} {src.size} -> {maybe.map ByteArray.size}"
    save ".set" (FirstPath.set? src name)
    if let some (o,_) := FirstPath.original? src name then
      let slot := o.root.runtime.va + (2*o.rows.dropLast.length+1)*o.root.f.width
      for j in [0:o.root.f.width] do
        save (".held" ++ toString j) ((FirstPath.choose? src name [⟨slot+j,1⟩]).map FirstPath.Plan.output)
