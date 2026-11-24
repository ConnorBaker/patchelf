import GeneralNumeric
open Editor Header Dynamic Acquisition Fit.Local
open private image Image.pool Image.strtab Image.operandQuery Image.operands Operand.role Operand.index Operand.offset from Editor.Dynamic
private def check (src name : ByteArray) : Except String String := do
  let v ← image src
  let q := (Image.operandQuery v src.size).run
  let ops ← q.run src
  let some r := ops.find? (fun op => Operand.role op == .dynamic 29) | throw "expected RUNPATH"
  let some sym := ops.find? (fun op => Operand.role op == .symbol) | throw "expected named symbol"
  let i := Operand.index r
  let word := Operand.offset sym
  let old ← StringPool.lookup (Image.pool v) i
  let raw := StringPool.fillPath old name
  let pos := (Image.strtab v).file.pos+i
  let accepted (off : Nat) (bytes : ByteArray) :=
    if h : numericPermission v src off bytes = true then
      let witness : { _unit : Unit // Image.operands (inFile v (emit src [(off,bytes)])) (emit src [(off,bytes)]) = Image.operands v src } :=
        ⟨(),numeric off h⟩
      some witness.val
    else none
  let positives := [accepted pos raw,accepted word ((Area.mk word 4).bytes src),accepted word (ByteArray.empty.push (src[word]! ^^^ 1))].map Option.isSome
  return s!"{positives} operands {ops.length} spans {q.spans src |>.length} bytes {(q.spans src).foldl (fun k a => k+a.len) 0}"

def main (args : List String) : IO Unit := do
  let path::files := args | throw (IO.userError "expected path and input libraries")
  for file in files do IO.println (← IO.ofExcept (check (← IO.FS.readBinFile file) path.toUTF8))
