import WheelDirectory
import FileRealization
import Roster
open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image readings pathRetirement assignNames hasProgram place keepDynamicObjects windows expected held
  Reference.mk Operand.mk Operand.offset observedAt from Editor.Dynamic
open private role idx spelling from Resident
open private Image.operandQuery from Editor.Dynamic
namespace Wheel
deriving instance DecidableEq for Operand
def Delivered (src out : ByteArray) (req : Request) : Prop :=
  edit src req none = .ok out ∧ Realizes src out req ∧
    ∃ os, (image src >>= (Image.dynamicObjects · src)) = .ok os ∧
      (image out >>= (Image.dynamicObjects · out)) = .ok os

/-- Resolve the proposed references and initialized objects through the windows supplied by the original file. -/
def readWrites (src : ByteArray) (ws : Writes) (v fresh : Image) (want : Observations) :
    Option {r : List Reference × List (Nat × Nat × ByteArray) //
      Image.references fresh (emit src ws) = .ok r.1 ∧ readings r.1 = want ∧
      Image.dynamicObjects v src = .ok r.2 ∧ Image.dynamicObjects fresh (emit src ws) = .ok r.2 ∧
      keepDynamicObjects v fresh src (emit src ws) = .ok ()} := do
  let view := View.schedule src ws
  let ⟨ops,hops⟩ ← acquire (view.run (Image.operandQuery fresh view.size).run)
  have ho : Image.operands fresh (emit src ws) = .ok ops := by
    simpa only [view,View.schedule_eq,View.run_source,View.source_size,Image.operands] using hops
  let ⟨selected,reread,wanted⟩ ← Fit.referencesAt (Image.pool fresh) ops want ho rfl
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨seen⟩ ← verified ((view.run (Image.objectValues fresh).run).toOption = some os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := by
    simpa only [view,View.schedule_eq,View.run_source,Image.dynamicObjects] using okOfSome seen
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    simp [keepDynamicObjects,oldObj,obj,require,bind,Except.bind,pure,Except.pure]
  return ⟨(selected,os),reread,wanted,oldObj,obj,keeps⟩

/-- Interpret the elected numeric, original-pool and placement writes in order.
    A moved pool with retired text may select another assignment in the ordinary editor. -/
def withWrites (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      StoredPaths src (emit src ws) req → Option α) : Option α := do
  let ⟨v,rs,support,retired,pool,ix,hv,hr,hs,hc,hq⟩ ← (nameAssignment src req false).toOption
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ retired.map (fun (i,b) => ((Image.strtab v).file.pos+i,b)) ++ move
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨fixed⟩ ← verified ((!retired.isEmpty && !move.isEmpty) = false ∨
    (expected v fresh src (emit src ws) rs req support.2 retired).all (fun pair => held (emit src ws) pair.1))
  let ⟨(_,os),reread,wanted,oldObj,obj,keeps⟩ ← readWrites src ws v fresh ((readings rs).map req)
  let win (im : Image) (i n : Nat) := Fit.projected src ws ⟨(Image.strtab im).file.pos+i,n⟩
  let ⟨stored⟩ ← verified (∀ x ∈ retired, win v x.1 x.2.size = x.2 ∧ win fresh x.1 x.2.size = x.2)
  have each : ∀ w ∈ windows v fresh (emit src ws) retired, w.2.1 = w.1 ∧ w.2.2 = w.1 := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    simpa only [win,Fit.projected,View.schedule_eq,View.source,Area.bytes] using stored x hx
  have execute (page : Option Nat) (placement : place v src pool page (some support) false = .ok move) :
      edit src req page = .ok (emit src ws) := by
    apply Fit.fromAssignment ⟨v,rs,support,retired,pool,ix,hv,hr,hs,hc,hq⟩ program absent placement rfl geom keeps reread wanted
      (List.all_eq_true.mpr fun w hw => decide_eq_true (each w hw)) fixed
  finish (pool.size == (Image.pool v).size) ws fresh geom (by
    constructor
    · refine ⟨execute none placed,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
        os,?_,?_⟩
      · simp [hv,oldObj,bind,Except.bind]
      · simp [geom,obj,bind,Except.bind]
    · intro same page
      change (pool.size == (Image.pool v).size) = true at same
      exact execute page (by simpa only [place,same,ite_true] using placed))
    ⟨_,by simp only [pathWindows,hv,hr,hs,hc,geom,bind,Except.bind,pure,Except.pure],each⟩

def withNames (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      Option α) : Option α := withWrites src req fun r ws g hg a _ => finish r ws g hg a

def ticket (src old new : ByteArray) : Option {p : Bool × Writes //
    let req := replaceNeeded [(old,new)]
    Delivered src (emit src p.2) req ∧ (p.1 = true → ∀ page, edit src req page = .ok (emit src p.2))} :=
  withNames src (replaceNeeded [(old,new)]) fun resident ws _ _ action => some ⟨(resident,ws),action⟩

def second (src old new : ByteArray) : Option {ws : Writes // Delivered src (emit src ws) (replaceNeeded [(old,new)])} :=
  (ticket src old new).map fun t => ⟨t.val.2,t.property.1⟩
end Wheel
