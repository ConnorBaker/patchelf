import Objects
open Editor Header Dynamic Fit
open private Image Image.pool Image.strtab Image.dynamic Image.operands Image.dynamicObjects image Operand Operand.role Operand.index Role.isPath from Editor.Dynamic

def inspect (src : ByteArray) (name : String) (extra : Option (Nat × ByteArray)) : Except String String := do
  let v ← image src
  let [op] := (← Image.operands v src).filter (fun o => Role.isPath (Operand.role o)) | throw "missing single path"
  let i := Operand.index op
  let old ← StringPool.lookup (Image.pool v) i
  let w := extra.getD ((Image.strtab v).file.pos+i,StringPool.fillPath old name.toUTF8)
  let oldHits ← Image.dynamicObjects v src
  let out := emit src [w]
  let newImage ← image out
  let newHits ← Image.dynamicObjects newImage out
  let license := acquireObjects v src [w]
  return s!"license={license.isOk},original={oldHits.length},emitted={newHits.length},equal={oldHits==newHits}"

def main (args : List String) : IO Unit := do
  let file :: request :: more := args | throw (IO.userError "expected file request [offset byte]")
  let extra ← match more with
    | [] => pure none
    | [pos,n] => pure (some (pos.toNat!,ByteArray.empty.push n.toNat!.toUInt8))
    | _ => throw (IO.userError "expected offset byte")
  IO.println (← IO.ofExcept (inspect (← IO.FS.readBinFile file) request extra))
