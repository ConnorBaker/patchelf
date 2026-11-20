import CacheModeStage
import CacheModeDispatch
import FitPlanSource
import FittingConversion
import FittingRelocations
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases ResolutionCache.Projection
open OriginalComparison.ForceCLI Patchelf.Research.FreshPath
namespace CacheFitImage.TwoMode

def actionsFrom (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String)
    (a : Ready src pe.elf) (mid : ParsedElf) (parsed : parse (emit src a.x.val)=.ok mid)
    (f : Stage force (emit src a.x.val) text dest mid)
    (phase : ∀ debug frame, flagPathResult (options dest debug force) (cachedState (emit src a.x.val) mid frame) text = .ok (.bytes (emit (emit src a.x.val) f.plan.words))) :
    Except String (Actions force src text pe dest files) := do
  let clean := emit src a.x.val
  let grp := kept a.after
  let ⟨rp,hr⟩ ← peek "runpath" (Run.dynStrings pe.elf .runpath)
  let ⟨op,ho⟩ ← peek "rpath" (Run.dynStrings pe.elf .rpath)
  if yes : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS)=false ∧
      (rp.getLast?.orElse (fun _ => op.getLast?) != some text)=true ∧ text.isEmpty=false ∧ (pathProgramReads src pe.elf).isEmpty=true then
    have drop := a.drop parsed (Array.isEmpty_iff.mp yes.2.2.2)
    have pb {α β : Type} (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
    have d : flagDropResolutionCache.run (initialPathState src pe) = pure ((),cachedState clean mid (.common grp)) := by
      simpa [cachedState,clean,grp] using drop
    return ⟨a,mid,f,by
      intro debug
      have call := dispatch_when (options dest debug force) dest files src text pe yes.1 hr ho force
      have changed := yes.2.1
      simp at changed
      simp [changed,yes.2.2.1] at call
      have written := phase debug (.common grp)
      have step := after_drop clean _ text mid f.validation.pe (.common grp) (options dest debug force)
        f.changed f.validation.result f.relocation written
      exact call.trans (by simp only [d,pb]; exact step)⟩
  throw "outside original typed action profile"
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.actionsFrom
