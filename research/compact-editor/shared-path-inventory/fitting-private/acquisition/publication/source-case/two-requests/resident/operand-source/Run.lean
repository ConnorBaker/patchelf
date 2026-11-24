import CheckTrace
import SourceFile
open Editor Header Dynamic NeededGeometry PackageOperands
open private Image Image.operandAbi Image.operandTable from Editor.Dynamic
open private emptyPool headArea from NumericSource
private def traces (src name : ByteArray) := do
  let e ← original src name
  let ws := assignment e.q e.pos e.v e.n
  let head := headArea.bytes src
  let f := format head
  let view := fun k => emptyPool (Fit.Local.inFile (shape e.tables e.f e.dyn e.str e.load e.p e.l (e.q.active k)) src)
  let prior := view e.q.old; let next := view e.n
  let _ ← PackageTrace.checked src ws (Image.operandAbi prior head f) (Image.operandAbi next head f)
  let _ ← PackageTrace.checked src ws (Image.operandTable prior head f 11 6 11) (Image.operandTable next head f 11 6 11)
  return ()
#eval show IO Unit from do
  let root ← IO.getEnv "PKG_LAW_INPUTS"
  for name in ["bfd","bfd-stripped","gold","gold-stripped"] do
    let src ← IO.FS.readBinFile (root.get! ++ "/" ++ name ++ ".so")
    let admitted := (Resident.sourceFile src "source-data.so" "otherABI.so").isSome
    let immutable := (traces src "otherABI.so".toUTF8).isSome
    let missing := (Resident.sourceFile src "source-data.so" "absent-name.so").isSome
    unless admitted && immutable && !missing do throw <| IO.userError name
    IO.println s!"{name}: source file law {admitted}, ABI and symbol/hash trace law {immutable}, absent resource {missing}"
