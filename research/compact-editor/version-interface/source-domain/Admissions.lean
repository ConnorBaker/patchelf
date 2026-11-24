import Slot
import SourceFile

open Editor Editor.Dynamic Editor.Header
open private geometryOwners Image Image.pool Image.ps Image.editReads hasProgram pathRetirement
  Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.width from Editor.Dynamic
open private atIndex stored from Editor.StringPool
open private window from NeededGeometry

/-- Stop at the first rejected member of the actual original-file constructor's prefix. -/
private def firstCondition (src : ByteArray) (wanted new : String) : Except String String := do
  let tabs ← readDirectory src
  let (f,dyn,str) ← (geometryOwners tabs).run.run src
  let some q := window src f dyn.file | return "window"
  let p := str.file.bytes src
  let old ← StringPool.lookup p q.old
  if old = new.toUTF8 || (q.before ++ q.after).any (fun r => r.1 == 1) then return "need-count-or-identity"
  if ((atIndex p new.toUTF8 q.old) <|> stored p new.toUTF8).isNone then return "requested-spelling-absent"
  let some e := NeededGeometry.original src new.toUTF8 | return "later-original-geometry"
  let v := Fit.Local.inFile (NeededGeometry.shape e.tables e.f e.dyn e.str e.load e.p e.l (e.q.active e.q.old)) src
  let req := replaceNeeded [(wanted.toUTF8,new.toUTF8)]
  let support ← Image.editReads v src e.refs req
  unless hasProgram (Image.ps v) do return "no-program"
  unless (← pathRetirement v src support.2 e.refs req false).isEmpty do return "path-retirement"
  for ref in e.refs do
    let op := Reference.toOperand ref
    let n := (req (Operand.role op,Reference.name ref)).2
    if n != Reference.name ref then
      let pick := Resident.winner (Image.pool v) req ref
      unless !n.data.contains 0 && Resident.firstStored (Image.pool v) (Operand.index op) n == some pick &&
        pick < 256^(Operand.width op) do return "changed-operand"
  if !e.refs.any (fun r => Operand.role (Reference.toOperand r) == .dynamic 29) then return "missing-runpath"
  return "geometry-and-roles-ok"

private def var (name : String) : IO String := do
  let some x ← IO.getEnv name | throw (IO.userError name)
  return x

#eval show IO Unit from do
  let src ← IO.FS.readBinFile (← var "ELF")
  let new ← var "NEW"
  IO.println (← IO.ofExcept (firstCondition src (← var "OLD") new))
  match Resident.certifiedWrites src (← var "OLD") new with
  | none => IO.println "dependency-refused"
  | some w =>
    IO.FS.writeBinFile (← var "PREDICT_NEEDED") (emit src w.val)
    IO.println s!"dependency-writes {w.val.map (fun x => x.2.size)}"
  match Fit.qualify src (← var "WANTED_PATH") with
  | .error err => IO.println s!"path-refused {err}"
  | .ok out =>
    IO.FS.writeBinFile (← var "PREDICT_PATH") out.val
    IO.println "path-qualified"
