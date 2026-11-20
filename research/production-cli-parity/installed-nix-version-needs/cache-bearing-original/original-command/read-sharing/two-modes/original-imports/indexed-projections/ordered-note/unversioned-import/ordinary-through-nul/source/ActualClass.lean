import ClassEffect
import PlainClassEquation
import ProjectedStored
import NoteThroughFitting
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open Patchelf.Research Soname ResolutionCache.Phases ResolutionCache.Projection CacheFitImage.TwoMode
namespace OrdinaryFitting.SourceClass.Derived
private theorem setOrdinary (c : Conversion src text) (early : StoredAbsence src text)
    (chosen : replaceSlot src text false page none = .ok out) :
    setClassPath src text false none page keep = .ok out := by
  have e := early.first c.v
  cases h : StoredRunpath.setWithCapacity c.v src text with
  | ok result => simp [h,Except.toOption] at e
  | error why => simp [setClassPath,c.header,h,early.same,c.refsRead,c.present,chosen,bind,Except.bind,pure,Except.pure]

theorem cacheAccepted (cls : setClassPath b text false none 4096 false = .ok out)
    (parsed : validateBytes out=.ok ()) (note : f.check out=.ok ()) :
    flagPathResult (options dest dbg false) (cachedState b mid f) text=.ok (.bytes out) := by
  have early : cacheFreePath? (options dest dbg false) b text false f=some out := by
    simp [cacheFreePath?,options,cls,parsed,note,Except.toOption,Except.isOk,Except.toBool,guard]
  simp only [flagPathResult,cachedState,Option.isSome_none,early]; rfl

attribute [local irreducible] emit replaceSlot setClassPath flagPathResult

def ordinary (src text : ByteArray) (dest : String) (a : Ready src e) (mid : ParsedElf)
    (p : PlainForce.Plan (emit src a.x.val) text mid.elf)
    (stage : Stage false (emit src a.x.val) text dest mid) (words : stage.words=p.writes false) :
    Except String (PLift (∀ dbg, flagPathResult (options dest dbg false)
      (cachedState (emit src a.x.val) mid (.common (kept a.after))) text=.ok (.bytes (emit (emit src a.x.val) stage.words)))) := do
  let b := emit src a.x.val
  let ⟨n,_⟩ ← CacheFitImage.licensedNotes src a stage.words
  let ⟨early⟩ ← storedFrom src text a.x.val a.valid
  let some c := conversion b text | throw "ordinary class source selectors"
  let ⟨some st,source⟩ ← marked (fittedSource b text false 4096 none) | throw "identity fitted source"
  let ⟨bounds⟩ ← demand ((c.old == text)=false ∧ (c.v.i386Pages b).isNone=true ∧ c.v.format.wide=true ∧
    c.v.sections.any (·.kind == 0x6ffffffd)=false) "ordinary class source mode"
  let ⟨body⟩ ← selectedBody p st a.v 4096 (words ▸ n.valid) (words ▸ n.values.1)
  have slot := replaceSlot_stage b text 4096 c bounds.1 (Option.isNone_iff_eq_none.mp bounds.2.1) bounds.2.2.1 bounds.2.2.2

  have selected : replaceSlot b text false 4096 none = .ok (emit b stage.words) := by
    rw [source] at slot
    rw [words]; exact slot.trans body
  have notes := (commonNotes n.values.1 (n.values.2.1.trans a.realize.2.2.2)).2
  have valid : validateBytes (emit b stage.words)=.ok () := by
    unfold validateBytes
    rw [stage.validation.result]
    exact stage.validation.validation
  return ⟨fun dbg => cacheAccepted (setOrdinary c early selected) valid notes⟩
end OrdinaryFitting.SourceClass.Derived
#print axioms OrdinaryFitting.SourceClass.Derived.ordinary
