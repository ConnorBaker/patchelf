import Editor.FirstRunpath
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image Image.ps Image.ss Image.metadata image Image.placementReads from Editor.Dynamic

private def probes (src path : ByteArray) : Except String (List String) := do
  let original ← image src
  let ps := Image.ps original
  let ss := Image.ss original
  let (support,spans) ← Image.placementReads original src
  let r ← CallbackSource.acquire src path 29
  let out ← r.finish src path 29
  let (_,finalPs) ← Section.rows out true
  let [load] := finalPs.toList.filter (fun p => p.kind == 1 && p.va ≤ r.va-8 &&
      r.va+r.len ≤ p.va+p.file.len) | throw "finalizer is not in one backed LOAD"
  let f := format src
  let cell := f.encode r.legacy f.width
  let array := cell ++ src.extract r.arr (r.arr+r.len)
  let mut rows := []
  for (role,payload,anchor) in [("cell",cell,r.va-8),("array",array,r.va-8),
      ("entire-load",load.file.bytes out,load.va)] do
    for q in none :: pageSizes.map some do
      for writable in [false,true] do
        for residue in [false,true] do
          for alignment in [8,r.alignment] do
            let result := freshPlace src payload ps ss (Image.metadata original) support spans alignment q none writable residue
            let desc := match result with
              | .ok (off,va,ws) => s!"ok\t{off}\t{va}\t{ws.length}"
              | .error error => s!"error\t{error}"
            rows := s!"{role}\t{payload.size}\t{anchor}\t{q.getD 0}\t{writable}\t{residue}\t{alignment}\t{desc}" :: rows
  return rows.reverse

/-- A placement discriminator: keep the candidate's path and version publication,
    but let the existing general allocator choose the active finalizer array's backing. -/
private def independentArray (out : ByteArray) : Except String ByteArray := do
  let v ← image out
  let ps := Image.ps v
  let ss := Image.ss v
  let scope ← Section.inSections out ss
  let a ← scope.lookup ".fini_array".toUTF8
  let d ← scope.lookup ".dynamic".toUTF8
  let f := format out
  let (support,spans) ← Image.placementReads v out
  let (pos,va,ws) ← freshPlace out (a.file.bytes out) ps ss (Image.metadata v) support spans a.alignment none
  let rows ← wordsIn f (d.file.bytes out)
  let i ← FirstRunpath.only (rows.zipIdx.filterMap fun ((tag,value),i) =>
    if tag == 26 && value == a.va then some i else none)
  return emit out (ws ++ [f.putWord (d.file.pos+16*i) 8 va,
    f.putWord a.base (f.rowAddress false) va, f.putWord a.base (f.rowOffset false) pos])

#eval show IO Unit from do
  let some dir ← IO.getEnv "PLACEMENT_PACKAGE" | throw (IO.userError "missing package")
  let src ← IO.FS.readBinFile (dir++"/vexe-lld")
  let path ← IO.FS.readBinFile (dir++"/path")
  let results ← IO.ofExcept (probes src path)
  let out ← IO.FS.readBinFile (dir++"/official")
  let alt ← IO.ofExcept (independentArray out)
  IO.FS.writeBinFile (dir++"/independent-array") alt
  IO.println (String.intercalate "\n" results)
