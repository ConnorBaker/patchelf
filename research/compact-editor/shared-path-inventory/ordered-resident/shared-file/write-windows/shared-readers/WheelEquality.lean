import SourceReaders
import WheelStage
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

open Wheel
namespace ReaderDomain
def oldWithNames (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      Option α) : Option α := do
  let ⟨v,rs,support,retired,pool,original,hv,hr,hs,hc,hq⟩ ← (nameAssignment src req false).toOption
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let some _ := rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) | none
  let ⟨empty⟩ ← verified (retired = [])
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨ix,permit⟩ ← acquire (retainIndices src pool support.2 rs req false original)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ move
  let ⟨fresh,geom⟩ ← Projected.predicted src ws
  let ⟨stored⟩ ← verified (Image.pool fresh = pool)
  let view := View.schedule src ws
  let ⟨ops,hops⟩ ← acquire (Projected.viewRun view (Image.operandQuery fresh view.size).run)
  have ho : Image.operands fresh (emit src ws) = .ok ops := by
    simpa only [view,View.schedule_eq,Projected.runCurrent,View.run_source,View.source_size,Image.operands] using hops
  let ⟨selected,reread,wanted⟩ ← Fit.referencesAt pool ops ((readings rs).map req) ho stored
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨after,hafter⟩ ← acquire (Projected.viewRun view (Image.objectValues fresh).run)
  have freshObj : Image.dynamicObjects fresh (emit src ws) = .ok after := by
    simpa only [view,View.schedule_eq,Projected.runCurrent,View.run_source,Image.dynamicObjects] using hafter
  let ⟨same⟩ ← verified (after = os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := freshObj.trans (congrArg Except.ok same)
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  have execute (page : Option Nat) (placement : place v src pool page (some support) false = .ok move) :
      edit src req page = .ok (emit src ws) := by
    apply Fit.fromAssignment ⟨v,rs,support,retired,pool,original,hv,hr,hs,hc,hq⟩ program absent permit placement ?_ geom keeps reread wanted ?_ ?_
    · simp [empty,ws]
    · simp [empty,windows]
    · simp [empty]
  finish (pool.size == (Image.pool v).size) ws fresh geom (by
    constructor
    · refine ⟨execute none placed,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
        os,?_,?_⟩
      · simp [hv,oldObj,bind,Except.bind]
      · simp [geom,obj,bind,Except.bind]
    · intro same page
      change (pool.size == (Image.pool v).size) = true at same
      exact execute page (by simpa only [place,same,ite_true] using placed))


private abbrev Runner := {f : {α : Type} → View → Query α → α // ∀ {α : Type} (v : View) (q : Query α), f v q = q.run v}
private def previous : Runner := ⟨@Projected.viewRun,fun v q => Projected.runCurrent v q⟩
private def current : Runner := ⟨@View.run,fun _ _ => rfl⟩
private def common (runner : Runner) (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      Option α) : Option α := do
  let ⟨v,rs,support,retired,pool,original,hv,hr,hs,hc,hq⟩ ← (nameAssignment src req false).toOption
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let some _ := rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) | none
  let ⟨empty⟩ ← verified (retired = [])
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨ix,permit⟩ ← acquire (retainIndices src pool support.2 rs req false original)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ move
  let ⟨fresh,geom⟩ ← Wheel.predicted src ws
  let ⟨stored⟩ ← verified (Image.pool fresh = pool)
  let view := View.schedule src ws
  let ⟨ops,hops⟩ ← acquire (runner.val view (Image.operandQuery fresh view.size).run)
  have ho : Image.operands fresh (emit src ws) = .ok ops := by
    simpa only [view,View.schedule_eq,runner.property,View.run_source,View.source_size,Image.operands] using hops
  let ⟨selected,reread,wanted⟩ ← Fit.referencesAt pool ops ((readings rs).map req) ho stored
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨after,hafter⟩ ← acquire (runner.val view (Image.objectValues fresh).run)
  have freshObj : Image.dynamicObjects fresh (emit src ws) = .ok after := by
    simpa only [view,View.schedule_eq,runner.property,View.run_source,Image.dynamicObjects] using hafter
  let ⟨same⟩ ← verified (after = os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := freshObj.trans (congrArg Except.ok same)
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  have execute (page : Option Nat) (placement : place v src pool page (some support) false = .ok move) :
      edit src req page = .ok (emit src ws) := by
    apply Fit.fromAssignment ⟨v,rs,support,retired,pool,original,hv,hr,hs,hc,hq⟩ program absent permit placement ?_ geom keeps reread wanted ?_ ?_
    · simp [empty,ws]
    · simp [empty,windows]
    · simp [empty]
  finish (pool.size == (Image.pool v).size) ws fresh geom (by
    constructor
    · refine ⟨execute none placed,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
        os,?_,?_⟩
      · simp [hv,oldObj,bind,Except.bind]
      · simp [geom,obj,bind,Except.bind]
    · intro same page
      change (pool.size == (Image.pool v).size) = true at same
      exact execute page (by simpa only [place,same,ite_true] using placed))


theorem withNames {α : Type} (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      Option α) : oldWithNames src req finish = Wheel.withNames src req finish := by
  have eq : previous = current := Subtype.ext (by funext α v q; exact Projected.runCurrent v q)
  calc
    oldWithNames src req finish = common previous src req finish := by
      simp only [oldWithNames,common,ReaderEquality.predicted]; rfl
    _ = common current src req finish := congrArg (fun run => common run src req finish) eq
    _ = Wheel.withNames src req finish := rfl
end ReaderDomain
