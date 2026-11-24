import Roster
open Editor Editor.Dynamic
open private Operand Operand.offset Operand.role Operand.width Operand.index Image Image.operands Image.dynamicObjects Image.pool Image.strtab
  Image.references Image.editReads image pathRetirement Role.isPath from Editor.Dynamic
namespace Fit
private def sig (op : Operand) := (Operand.role op, Operand.offset op, Operand.width op, Operand.index op)

private def inspect (src name : ByteArray) : Except String (ByteArray × String) := do
  let v ← image src
  let ops ← Image.operands v src
  let [op] := ops.filter (fun o => Role.isPath (Operand.role o)) | throw "requires a single path row"
  let i := Operand.index op
  let old ← StringPool.lookup (Image.pool v) i
  let pre := (Image.pool v).extract 0 i
  let post := (Image.pool v).extract (i+old.size+1) (Image.pool v).size
  let raw := StringPool.fillPath old name
  let out := Header.emit src [((Image.strtab v).file.pos+i,raw)]
  let f ← image out
  let fresh ← Image.operands f out
  let refs ← Image.references v src
  let support ← Image.editReads v src refs (setSearchPath false name)
  let retirement := fun keep => pathRetirement v src support.2 refs (setSearchPath false name) keep
  let covered := ops.all (fun x =>
    if Role.isPath (Operand.role x) then Operand.role x == .dynamic 29 && Operand.index x == pre.size
    else (StringPool.lookup pre (Operand.index x)).isOk || pre.size + old.size ≤ Operand.index x)
  let window := fun keep => ((original src name keep).toOption.map Subtype.val == some out)
  let same := fun keep => ((retirement keep).toOption == some [(i,raw)])
  let frames := (fresh.map sig == ops.map sig) && ((← Image.dynamicObjects v src) == (← Image.dynamicObjects f out))
  unless covered && frames && Image.pool v == pre ++ old.push 0 ++ post && Image.pool f == pre ++ raw ++ post &&
      (Image.strtab v).file.pos == (Image.strtab f).file.pos && name.size ≤ old.size && !name.data.contains 0 &&
      ops.all (fun x => !Role.isPath (Operand.role x) || pre.size < 256^Operand.width x) &&
      !cacheMarker src && (← Header.check src) == () do throw "structural frame or source condition failed"
  return (out,s!"operands={ops.length} paths=1 original-index={i} physical-bytes={raw.size} numeric/objects/roles=true retirement={same false}/{same true} prediction={window false}/{window true}")

def run (file path dest : String) : IO Unit := do
  let (out,diagnosis) ← IO.ofExcept (inspect (← IO.FS.readBinFile file) path.toUTF8)
  IO.FS.writeBinFile dest out
  IO.println diagnosis
end Fit

def main (args : List String) : IO Unit := do
  let [file,path,out] := args | throw (IO.userError "expected input, pathname and output")
  Fit.run file path out
