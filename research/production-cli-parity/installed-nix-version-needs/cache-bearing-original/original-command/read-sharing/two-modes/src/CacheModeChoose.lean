import CacheModeStage
import FittingConversion
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases ResolutionCache.Projection
namespace CacheFitImage.TwoMode
abbrev Phase (force : Bool) := ∀ {e : ElfFile} (src text : ByteArray) (dest : String) (a : Ready src e)
  (mid : ParsedElf) (f : Stage force (emit src a.x.val) text dest mid),
  Except String (PLift (∀ debug frame, flagPathResult (options dest debug force)
    (cachedState (emit src a.x.val) mid frame) text = .ok (.bytes (emit (emit src a.x.val) f.plan.words))))

def forcedPhase : Phase true := fun src text dest a mid f => do
  let c ← conversionFrom src text a.x.val a.v a.valid ((view_eq a.enough a.valid).trans a.model)
  let rows := (mid.elf.dynamic.getD #[]).filter (·.isRpathish)
  let ⟨chosen⟩ ← Research.Soname.demand ((decide (rows.size>1) || rows.any fun r => r.tag != .rpath &&
      (mid.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size))=true) "no original mode conversion"
  return ⟨by
    intro debug frame
    let plan : OriginalComparison.Source (options dest debug true) _ _ _ := {f.plan with schedule := f.plan.schedule}
    exact c.ordinary (st:=cachedState (emit src a.x.val) mid frame) (opts:=options dest debug true) rfl rfl plan chosen⟩
end CacheFitImage.TwoMode
