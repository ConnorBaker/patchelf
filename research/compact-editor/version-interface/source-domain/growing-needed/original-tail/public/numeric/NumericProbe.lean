import SourcePublication
open Editor Header Dynamic FileReading
open private Image Image.pool Image.references image Reference Reference.toOperand Reference.name
  Operand.offset Operand.role Image.operands from Editor.Dynamic
open private wanted from SourceOperands
namespace Wheel.Origin

private def trial (src old new : ByteArray) (ws : Writes) : Option Unit := do
  let ⟨v,_⟩ ← acquire (image src)
  let ⟨rs,_⟩ ← acquire (Image.references v src)
  let pool := Image.pool v ++ new.push 0
  let ⟨table,_⟩ ← acquire (readDirectory src)
  let ⟨fixed⟩ ← TableTransport.directories src ws pool.size
  have good : readDirectory (emit src ws) = .ok (TableTransport.proposal v pool.size table) := by
    obtain ⟨_,_,_,_,_⟩ := fixed; simp_all
  let ⟨fresh,rows,⟨_,_,_,shape⟩⟩ ← TableTransport.structuralRows src ws table v pool old good
  let ⟨dyn⟩ ← dynamicFromSource src v fresh (rs.takeWhile isDynamic) old new (Image.pool v).size pool.size rows shape
  let ⟨_⟩ ← numericFromSource src ws fresh rs old new (Image.pool v).size dyn
  return ()

#eval show IO Unit from do
  let root := (← IO.getEnv "GROWTH_CASES").get!
  for name in ["default-fresh","single-fresh"] do
    let d := root++"/"++name
    let mid ← IO.FS.readBinFile (d++"/mid.so")
    let new := (← IO.FS.readFile (d++"/new")).toUTF8
    let old := "librelocanswer.so.1".toUTF8
    let some ⟨(_,ws),_⟩ := Wheel.sourceTicket mid old new | throw (IO.userError "unqualified source")
    let v ← IO.ofExcept (image mid)
    let rs ← IO.ofExcept (Image.references v mid)
    unless (trial mid old new ws).isSome do throw (IO.userError "whole fields declined")
    for role in [Role.dynamic 1,Role.versionFile] do
      let some r := rs.find? (fun r => Operand.role (Reference.toOperand r) == role && Reference.name r == old)
        | throw (IO.userError "source lacks tested role")
      let p := Operand.offset (Reference.toOperand r)
      let some (_,b) := ws.find? (·.1 == p) | throw (IO.userError "missing assignment")
      let miss := ws.filter (·.1 != p)
      let split := ws.flatMap fun (i,data) => if i == p then [(i,data.extract 0 2),(i+2,data.extract 2 data.size)] else [(i,data)]
      let bad := ws ++ [(p,b.set! 0 (b[0]!+1))]
      let separate := (trial mid old new split).isSome
      let same := emit mid split == emit mid ws
      unless same && separate && (trial mid old new miss).isNone && (trial mid old new bad).isNone do
        throw (IO.userError "failed omitted or overlapping last write control")
      IO.println s!"{name} offset {p}, width {b.size}: whole yes, omission no, overwritten no, identical split {separate}"
end Wheel.Origin
