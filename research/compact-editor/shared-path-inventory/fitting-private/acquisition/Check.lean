import Shape
open Editor Header Dynamic Acquisition
open private Image Image.active Image.strtab Image.pool Image.references Image.editReads
  Row Row.value Row.tag image unique programFor stringTag from Editor.Dynamic
open private namedQ fields from Shape

deriving instance BEq for Editor.Header.Entry

private def demand (ok : Bool) (why : String) : Except String Unit :=
  if ok then pure () else throw why

def qualify (src name : ByteArray) : Except String (ByteArray × Bool) := do
  let d ← readDirectory src
  let dyn ← unique (d.2.2.toList.filter (·.kind == 6)) "DYNAMIC"
  let some st := d.2.2[dyn.info]? | throw "link"
  demand (← programFor d.1.2 dyn).isSome "runtime"
  let v ← image src
  let rs := (Image.active v).filter fun r => stringTag (Row.tag r)
  let [path] := rs.filter (fun r => [15,29].contains (Row.tag r)) | throw "path count"
  demand (Row.tag path == 29) "tag"
  let index := Row.value path
  let pool := st.file.bytes src
  let old ← StringPool.lookup pool index
  demand (name.size ≤ old.size && !name.data.contains 0 && old != name) "fit"
  let lead := src.extract 0 st.file.pos
  let pre := pool.extract 0 index
  let post := pool.extract (index+old.size+1) pool.size
  let trail := src.extract st.file.stop src.size
  demand (pre.size == index && st.file == ⟨lead.size,(pre++old.push 0++post).size⟩ &&
    (lead++pre)++old.push 0++(post++trail) == src) "original ranges"
  let pos := (lead++pre).size
  let ws : Writes := [(pos,StringPool.fillPath old name)]
  let t ← Section.rows src false
  demand (t.1 == d.2.1 && t.2 == d.2.2 && directoryFree src pos (old.size+1)) "directory"
  let check := fun (as : List Area) => preserves src as ws && as.all (·.stop ≤ src.size)
  for label in [".dynamic",".dynstr"] do
    demand (check ((namedQ label.toUTF8 t).spans src)) "section trace"
  demand (check ((fields dyn st).spans src)) "DYNAMIC trace"
  for r in rs do
    if Row.tag r != 29 then let _ ← StringPool.lookup pre (Row.value r)
  let refs ← Image.references v src
  let (_,spans) ← Image.editReads v src refs (setSearchPath false name)
  return (emit src ws,preserves src spans ws)

def main (args : List String) : IO Unit := do
  let [file,name,out] := args | throw (IO.userError "input name output")
  let (proposal,agrees) ← IO.ofExcept (qualify (← IO.FS.readBinFile file) name.toUTF8)
  IO.FS.writeBinFile out proposal
  IO.println s!"source-qualified; assignment respects registered memory: {agrees}"
