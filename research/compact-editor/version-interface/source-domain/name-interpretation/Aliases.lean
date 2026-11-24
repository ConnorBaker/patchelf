import WheelFile
open Editor Header Dynamic
open private Image image Image.pool Image.references Reference Reference.name Reference.toOperand
  Operand Operand.mk Operand.role Operand.index Operand.offset Operand.width from Editor.Dynamic

#eval show IO Unit from do
  let file := (← IO.getEnv "ROSTER_SOURCE").get!
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (image src)
  let rs ← IO.ofExcept (Image.references v src)
  let some r := rs.find? (fun r => Operand.role (Reference.toOperand r) == .dynamic 1) |
    throw (IO.userError "no dependency on original wheel")
  let orig := Reference.toOperand r
  let pool := Image.pool v
  let name := Reference.name r
  let other := pool.size
  let extended := pool ++ name.push 0
  let operand (role : Role) (k : Nat) := Operand.mk role (Operand.offset orig) (Operand.width orig) k
  let expect := [(Role.dynamic 1,name)]
  let check (role : Role) (k : Nat) := (Fit.localRoster extended [operand role k] expect).isSome
  unless check (.dynamic 1) (Operand.index orig) && check (.dynamic 1) other &&
      !check (.dynamic 14) other && !check (.dynamic 1) (other+1) do
    throw (IO.userError "unexpected role/spelling result")
  let loc := Operand.offset orig
  let width := Operand.width orig
  let f := format src
  unless (preserves src [⟨loc,width⟩] [(loc,f.encode (Operand.index orig) width)]) &&
      !(preserves src [⟨loc,width⟩] [(loc,f.encode other width)]) do
    throw (IO.userError "numeric subscriber failed to distinguish equal spellings")
  IO.println s!"{file}: {Operand.index orig} and {other} both spell the elected NEEDED; fixed numeric subscriber distinguishes them"
