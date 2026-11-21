import Applicable
import Transfer
import SelectedEq
import ObjectSource
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
abbrev action (raw : ByteArray) := fun rs : Array (Nat × ByteArray) =>
  rs.map fun (k,v) => if pathTag k then (15,visibleText raw) else (k,v)
abbrev objectCheck (src out : ByteArray) := (do
  need ((← SelectedOuter.priorobjects src) == (← SelectedOuter.priorobjects out)) "MIPS initial object value changed" : Except String Unit)
abbrev versionCheck (src raw out : ByteArray) := (do
  let _ ← mipsPathSource (← view src) src false
  SelectedOuter.priorRetain src out (some (action raw))
  need ((← SelectedOuter.priorobjects src) == (← SelectedOuter.priorobjects out)) "MIPS initial object value changed"
  retainRuntimeRelocations src out
  pure out : Except String ByteArray)

private theorem samePlacement (x : Ready src raw page)
    (good : archivedInsertion x.b raw 15 false none page false true (mipsPath:=true)=.ok out) :
    SelectedOuter.priorGrowth src raw 15 (fun b => archivedInsertion b raw 15 false none page false true (mipsPath:=true)) =
      SelectedOuter.priorGrowth src raw 15 (fun _ => .ok out) := by
  unfold SelectedOuter.priorGrowth
  cases h : SelectedOuter.priorversions src <;> simp only [x.original,x.scrub,good,bind,Except.bind]

private theorem remaining (x : Ready src raw page) (roles : SelectedOuter.priorRetain src out (some (action raw))=.ok ())
    (objects : objectCheck src out=.ok ()) (relocations : retainRuntimeRelocations src out=.ok ()) :
    versionCheck src raw out=.ok out := by
  unfold versionCheck
  simp only [x.original,x.scrub,roles,bind,Except.bind]
  unfold objectCheck at objects
  cases a : SelectedOuter.priorobjects src with
  | error err => simp [a,bind,Except.bind] at objects
  | ok old =>
    cases b : SelectedOuter.priorobjects out with
    | error err => simp [a,b,bind,Except.bind] at objects
    | ok new =>
      simp only [a,b,bind,Except.bind] at objects ⊢
      rw [objects]; exact (show (do retainRuntimeRelocations src out; pure out)=Except.ok out from by rw [relocations]; rfl)

theorem finishPublic (x : Ready src raw page)
    (roles : ∀ out, x.choice.plan.emit=.ok out → SelectedOuter.priorRetain src out (some (action raw))=.ok ())
    (objects : ∀ out, x.choice.plan.emit=.ok out → objectCheck src out=.ok ())
    (versions : ∀ out, x.choice.plan.emit=.ok out → SelectedOuter.priorGrowth src raw 15 (fun _ => .ok out)=versionCheck src raw out)
    (relocations : ∀ out, x.choice.plan.emit=.ok out → retainRuntimeRelocations src out=.ok ()) :
    ∃ out, setClassPath src raw true none page false=.ok out ∧ x.choice.plan.emit=.ok out ∧
      (x.o.move x.b raw).file.bytes out=x.o.pool.file.bytes x.b++raw.push 0 ∧
      (do (← view out).dynamicStrings out)=.ok (changed x.early.refs (visibleText raw)) ∧
      (do runtimeStrings (← view out) out)=.ok (changed x.early.refs (visibleText raw)) := by
  obtain ⟨out,em,allocated,pool,named,mapped⟩ := finishedChoice x.o x.b raw x.refs page x.layout x.choice x.roles
  rw [x.retained] at named mapped
  exact ⟨out,SelectedOuter.public_from_allocator x.early x.original x.scrub _
      (Patchelf.Research.FieldFusion.selected_eq x.o x.b raw x.refs page x.layout) ((samePlacement x allocated).trans
    ((versions out em).trans (remaining x (roles out em) (objects out em) (relocations out em)))),em,pool,named,mapped⟩

def objectAndRelocation (x : Ready src raw page) : Except String
    (PLift (∀ out, x.choice.plan.emit=.ok out → objectCheck src out=.ok () ∧ retainRuntimeRelocations src out=.ok ())) := do
  let ⟨_,old,new_⟩ ← Objects.original src x.o.v x.choice.plan (x.o.move x.b raw) _ x.choice.profile x.roles.geometry
  let ⟨rel⟩ ← originalRel src x.b raw x.o x.refs page x.choice x.original x.scrub x.roles
  return ⟨fun out em => ⟨Objects.check old (new_ out em),rel out em⟩⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.finishPublic
