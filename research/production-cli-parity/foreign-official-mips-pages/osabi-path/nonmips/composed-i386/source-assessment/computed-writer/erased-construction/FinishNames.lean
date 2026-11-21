import LinkedMeaning
import FinishSegments
open Patchelf Elf ClassView StoredNeeded I386Image Fields.Columns
namespace PoolAppend
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def Source.finish (o : Source src text) (refs : Array (Nat × ByteArray)) (tag : Nat) (out : ByteArray) : Except String ByteArray := do
  let checked ← view out
  let target ← repairMipsRldMap o.v src checked out
  let fresh ← checked.dynamicStrings target
  let value ← requestedCString target (o.move.file.pos+o.pool.file.len) text
  need (fresh==refs.push (tag,value) && (←runtimeStrings checked target)==fresh) "dynamic readback differs"
  for i in [:o.v.segments.size] do
    let some old := o.v.segments[i]? | throw "source segment"
    if old.kind != 0 && old.kind != 1 && old.kind != 2 && old.kind != 3 && old.kind != 6 && old.kind != 0x6474e552 then
      let some new := checked.segments[i]? | throw "target segment"
      need (old.file.bytes src == new.file.bytes target) "retained segment bytes differ"
  return target

def Prepared.finishGiven (o : Source src text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o))
    (names : (q.stage.model o).v.dynamicStrings (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)))
    (run : runtimeStrings (q.stage.model o).v (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)))
    (request : requestedCString (q.stage.model o).out (o.move.file.pos+o.pool.file.len) text=.ok (InterpSection.visible text)) :
    Except String (PLift (o.finish q.refs tag (q.stage.model o).out=.ok (q.stage.model o).out)) := do
  let p := q.stage.model o
  let ⟨machine⟩ ← demand (p.h .machine=3) "planned source machine differs"
  let ⟨segments⟩ ← p.segmentFrame s.frame o.v src
  return ⟨by
    have header := rowAt_eq (f:=p.format) p.src p.ws s.frame.install s.frame.header
    change p.format.field p.out p.format.header 0=p.h at header
    have repair : repairMipsRldMap o.v src p.v p.out=.ok p.out := by
      have hh : p.v.format.field p.out p.v.format.header 0 .machine=3 := (congrFun header .machine).trans machine
      simp [repairMipsRldMap,hh,pure,Except.pure]
    unfold Source.finish
    rw [p.parsed s.frame]
    simp only [bind,Except.bind]
    rw [repair]
    simp only [bind,Except.bind]
    rw [names,request]
    simp only [bind,Except.bind]
    rw [run]
    simp only [bind,Except.bind,beq_self_eq_true,Bool.and_self,need,ite_true,pure,Except.pure]
    exact p.finishSegments_ok o.v src segments (.ok p.out)⟩
end PoolAppend
#print axioms PoolAppend.Prepared.finishGiven
