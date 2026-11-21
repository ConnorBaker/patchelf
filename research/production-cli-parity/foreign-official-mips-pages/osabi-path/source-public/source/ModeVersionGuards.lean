import ModeVersionWorlds
import LinkedVersions
import ModeResidual
import ModeObjectCapture
import ModeRelocs
open Patchelf Elf ClassView StoredNeeded
set_option smartUnfolding false
set_option synthInstance.maxSize 2048
namespace ModeVersions

private theorem interpret (s : ModeWitness.Source src text tag) (bs : ByteArray) (ws : List ModeVirtual.World)
    (fresh : view bs=.ok s.v) (secs : PathVersionNeeds.sections bs s.v=.ok ds)
    (worlds : phtWorlds s.v (fun i => s.v.format.field bs s.v.format.program (s.v.phBase i)) .both=.ok ws)
    (read : ws.mapM (world s.v bs)=.ok values) (res : namedResidual s.v bs=.ok tail) :
    mipsPathVersions bs=.ok (ds,values,tail) := by
  unfold mipsPathVersions mipsVersionRead
  simp only [fresh,secs,View.worldValues,worlds,bind,Except.bind]
  change (do let ys ← ws.mapM (world s.v bs)
             let t ← mipsPathResidual s.v bs (← s.v.section bs ".dynamic") (← s.v.section bs ".dynstr")
             pure (ds,ys,t))=_
  rw [read]
  unfold namedResidual at res
  cases h : s.v.section bs ".dynamic" <;> cases p : s.v.section bs ".dynstr" <;>
    simp only [h,p,bind,Except.bind] at res ⊢ <;> first | contradiction | rw [res];rfl

def versions (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s) (mode : tag=15 ∨ tag=29) :
    Except String {vs // mipsPathVersions src=.ok vs ∧ mipsPathVersions (emit src s.ws)=.ok vs} := do
  let ⟨_,a,b⟩ ← linked s.toScene cap.reading
  let ⟨_,c,d⟩ ← mapped s cap mode
  let ⟨_,e,f⟩ ← residual s.toScene
  return ⟨_,interpret s src _ s.seen a cap.original c e,interpret s _ _ cap.freshView b cap.freshWorlds d f⟩

abbrev Retained (src out : ByteArray) :=
  (∃ vers, mipsPathVersions src=.ok vers ∧ mipsPathVersions out=.ok vers) ∧
  (∃ vals, mipsPathObjects src=.ok vals ∧ mipsPathObjects out=.ok vals) ∧ retainRuntimeRelocations src out=.ok ()

def retained (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s) (mode : tag=15 ∨ tag=29) :
    Except String (PLift (Retained src (emit src s.ws))) := do
  let ⟨z,h⟩ ← versions s cap mode
  let ⟨o⟩ ← ModeObjects.retained s cap
  let r ← ModeRelocations.source s cap
  return ⟨⟨⟨z,h⟩,o,r.retained⟩⟩

local instance : ReflBEq ByteArray := ⟨fun {a} => by cases a with | mk ds => exact beq_self_eq_true ds⟩
deriving instance ReflBEq for Span, MappedVersym.Lookup, VersionReference.Request, VersionReference.Binding
theorem finish (s : ModeWitness.Source src text tag) (h : Retained src (emit src s.ws))
    (roles : retainMipsRoles src (emit src s.ws) (some (setPathRefs tag none))=.ok ()) :
    mipsPathMode s.v src text tag=.ok (emit src s.ws) := by
  obtain ⟨⟨vs,oldV,newV⟩,⟨os,oldO,newO⟩,rel⟩ := h
  simp [mipsPathMode,s.plan,s.emitted,roles,oldV,newV,oldO,newO,rel,need,bind,Except.bind,pure,Except.pure]
end ModeVersions
#print axioms ModeVersions.retained
#print axioms ModeVersions.finish
