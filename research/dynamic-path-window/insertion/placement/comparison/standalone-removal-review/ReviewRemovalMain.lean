import StrippedPathMeaning
import StrippedGOTRemoval
open ElfDenotation Growth LocalRoles RoleCore DirectSpecification
private def inspect (src : Buffer) : Except String (Buffer × String) := do
  let before ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let admitted ← StrippedRemoval.admit before.val
  have success := StrippedRemoval.meaning_useful before.property admitted.proof
  match actual : StrippedRemoval.remove src with
  | .error e =>
    have impossible : False := by
      obtain ⟨_,_,_,ok,_⟩ := success
      rw [ok] at actual
      cases actual
    return impossible.elim
  | .ok dst =>
    let old ← StrippedRemoval.meaning src
    let new ← StrippedRemoval.meaning dst
    let gotOld ← RuntimeGOT.observe src
    let gotNew ← RuntimeGOT.observe dst
    let same := decide (new = pathMeaning none old)
    require same "actual interpreted meaning mismatch"
    let off := StrippedRemoval.position before.val admitted.kept.length
    let clear := match gotOld.got with
      | none => true
      | some value => decide (StrippedRemoval.Apart value.offset 8 off 8)
    let boundary := match DirectBoundary.readBoundary dst with
      | .ok _ => "ok"
      | .error e => "error:"++e
    return (dst,s!"actualUseful=certified;meaning={same};gotClear={clear};gotSame={decide (gotOld.got=gotNew.got)};targetBoundary={boundary}")
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match inspect source with
  | .error e => throw (IO.userError e)
  | .ok (dst,msg) => IO.FS.writeBinFile output dst.toByteArray; IO.println msg
