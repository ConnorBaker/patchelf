import WheelDirectory
import FileRealization
import Roster
open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image readings pathRetirement assign retainIndices hasProgram place keepDynamicObjects windows
  require Reference.mk Operand.mk Operand.offset observedAt from Editor.Dynamic
open private role idx spelling from Resident
open private Image.operandQuery from Editor.Dynamic
namespace Wheel
deriving instance DecidableEq for Operand
def Delivered (src out : ByteArray) (req : Request) : Prop :=
  edit src req none = .ok out ∧ Realizes src out req ∧
    ∃ os, (image src >>= (Image.dynamicObjects · src)) = .ok os ∧
      (image out >>= (Image.dynamicObjects · out)) = .ok os

/-- Predict the two phases from the input, including writes that relocate the
    selected pool. The four-byte version sites are independent of the path tag. -/
def withNames (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      Option α) : Option α := do
  let ⟨v,hv⟩ ← acquire (image src)
  let ⟨rs,hr⟩ ← acquire (Image.references v src)
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let some _ := rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) | none
  let ⟨support,orig⟩ ← acquire (Image.editReads v src rs req)
  let ⟨retired,ret⟩ ← acquire (pathRetirement v src support.2 rs req false)
  let ⟨empty⟩ ← verified (retired = [])
  have retire := ret.trans (congrArg Except.ok empty)
  let ⟨(pool,original),picked⟩ ← acquire (assign (format src) (Image.pool v) rs req false)
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨ix,permit⟩ ← acquire (retainIndices src pool support.2 rs req false original)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ move
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨stored⟩ ← verified (Image.pool fresh = pool)
  let view := View.schedule src ws
  let ⟨ops,hops⟩ ← acquire (view.run (Image.operandQuery fresh view.size).run)
  have ho : Image.operands fresh (emit src ws) = .ok ops := by
    simpa only [view,View.schedule_eq,View.run_source,View.source_size,Image.operands] using hops
  let ⟨selected,reread,wanted⟩ ← Fit.referencesAt pool ops ((readings rs).map req) ho stored
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨after,hafter⟩ ← acquire (view.run (Image.objectValues fresh).run)
  have freshObj : Image.dynamicObjects fresh (emit src ws) = .ok after := by
    simpa only [view,View.schedule_eq,View.run_source,Image.dynamicObjects] using hafter
  let ⟨same⟩ ← verified (after = os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := freshObj.trans (congrArg Except.ok same)
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  have execute (page : Option Nat) (placement : place v src pool page (some support) false = .ok move) :
      edit src req page = .ok (emit src ws) := by
    exact Fit.licensedRealization hv hr program orig retire picked absent permit placement
      (by simp [ws]) geom keeps reread wanted rfl (by simp)
  finish (pool.size == (Image.pool v).size) ws fresh geom (by
    constructor
    · refine ⟨execute none placed,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
        os,?_,?_⟩
      · simp [hv,oldObj,bind,Except.bind]
      · simp [geom,obj,bind,Except.bind]
    · intro same page
      change (pool.size == (Image.pool v).size) = true at same
      exact execute page (by simpa only [place,same,ite_true] using placed))

def ticket (src old new : ByteArray) : Option {p : Bool × Writes //
    let req := replaceNeeded [(old,new)]
    Delivered src (emit src p.2) req ∧ (p.1 = true → ∀ page, edit src req page = .ok (emit src p.2))} :=
  withNames src (replaceNeeded [(old,new)]) fun resident ws _ _ action => some ⟨(resident,ws),action⟩

def second (src old new : ByteArray) : Option {ws : Writes // Delivered src (emit src ws) (replaceNeeded [(old,new)])} :=
  (ticket src old new).map fun t => ⟨t.val.2,t.property.1⟩
end Wheel
