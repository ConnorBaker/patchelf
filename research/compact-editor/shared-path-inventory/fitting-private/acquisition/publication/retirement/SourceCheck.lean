import Retirement
open Editor Editor.Dynamic
open private Image.strtab Image.references Image.editReads Reference.toOperand Operand.role Operand.index Reference.name Role.isPath image from Editor.Dynamic

def qualification (src path : ByteArray) : Except String (Nat × Nat × Bool × ByteArray) := do
  let v ← image src
  let refs ← Image.references v src
  let [r] := refs.filter (fun t => Role.isPath (Operand.role (Reference.toOperand t)) && Reference.name t != path)
    | throw "expected a single changed path"
  unless Operand.role (Reference.toOperand r) == .dynamic 29 do throw "expected RUNPATH"
  let (_,spans) ← Image.editReads v src refs (setSearchPath false path)
  let free := Fit.freePrefix r refs
  let pos := (Image.strtab v).file.pos + Operand.index (Reference.toOperand r)
  let raw := StringPool.fillPath (Reference.name r) path free
  return (free,spans.length,Header.preserves src spans [(pos,raw)], Header.emit src [(pos,raw)])

def main (args : List String) : IO Unit := do
  let [file, path, expected, result] := args | throw (IO.userError "expected original, path, qualification, prediction")
  let (width,spans,qualified,predicted) ← IO.ofExcept (qualification (← IO.FS.readBinFile file) path.toUTF8)
  unless qualified == (expected == "yes") do throw (IO.userError "unexpected qualification")
  IO.FS.writeBinFile result predicted
  IO.println s!"{path} free={width} spans={spans} agreed={qualified}"

#print axioms Fit.retirement
