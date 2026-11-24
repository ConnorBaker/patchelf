import SourceFile
import Slot
open Editor Editor.Dynamic Editor.Header Acquisition
open private Image Image.pool Image.operands Image.references Row geometryQuery image from Editor.Dynamic
#eval show IO Unit from do
  let root := (← IO.getEnv "ROLE_EVIDENCE").get!
  for n in ["bound","early"] do
    let src ← IO.FS.readBinFile (root++"/fit/"++n++".so")
    let request ← IO.FS.readFile (root++"/fit/"++n++"-request")
    let expected ← IO.FS.readBinFile (root++"/fit/"++n++"-wanted")
    let .ok ⟨out,_⟩ := Fit.qualify src request | throw (IO.userError "lost FIT admission")
    unless out == expected do throw (IO.userError "wrong fitting prediction")
    IO.println s!"{n}: fitting constructor returned the original-derived expected bytes"
  for n in ["bfd","bfd-stripped","gold","gold-stripped"] do
    let src ← IO.FS.readBinFile (root++"/independent/"++n++".so")
    let some x := NeededGeometry.original src "otherABI.so".toUTF8 | throw (IO.userError "no source geometry")
    let ws := NeededGeometry.assignment x.q x.pos x.v x.n
    let same := Fit.Local.permits (geometryQuery x.tables).run src ws
    unless !same && x.q.old != x.n && (Resident.sourceFile src "source-data.so" "otherABI.so").isSome &&
        !(Resident.sourceFile src "source-data.so" "missing.so").isSome do throw (IO.userError "domain changed")
    IO.println s!"{n}: {x.q.old}→{x.n}, whole original geometry span agreement {same}"
