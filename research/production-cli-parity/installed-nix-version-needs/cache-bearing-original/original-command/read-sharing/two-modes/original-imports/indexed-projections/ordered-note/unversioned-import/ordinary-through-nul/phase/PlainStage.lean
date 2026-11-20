import PlainInputs
import PlainWrites
import CacheModeChoose
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases ResolutionCache.Projection
open OriginalComparison.ModeImage CacheFitImage
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Validate the selected schedule from the cache-free source model before reading
the path writer. The ground spelling and both row coordinates come from the source. -/
def plainStage (force : Bool) (src text : ByteArray) (dest : String) (a : Ready src e)
    (mid : ParsedElf) (p : PlainForce.Plan (emit src a.x.val) text mid.elf) :
    Except String (Σ stage : Stage force (emit src a.x.val) text dest mid,
      PLift (stage.words = p.writes force)) := do
  let clean := emit src a.x.val
  let ws := p.writes force
  let ⟨license⟩ ← Research.Soname.demand (Licensed clean ws []) "plain fitting words conflict"
  let h ← match h : Parse.parseHeader clean with
    | .ok v => pure (⟨v,h⟩ : {v : ElfHeader // Parse.parseHeader clean = Except.ok v})
    | .error _ => throw "missing plain header"
  let some pi := mid.elf.dynstrIdx | throw "missing plain pool"
  let checked ← validateOriginal clean ws h.val license h.property p.v.dynstr pi p.lo p.hi p.window.len text force
  let ⟨rel⟩ ← fittingRelocations src a ws
  let ⟨diff⟩ ← Research.Soname.demand (∃ w∈ws, w.1.bytes clean ≠ w.2) "unchanged fitting fields"
  have changed : clean ≠ emit clean ws := by
    intro same
    obtain ⟨w,mem,ne⟩ := diff
    exact ne (same ▸ emit_word license mem)
  return ⟨⟨ws,h.val,checked,changed,rel⟩,⟨rfl⟩⟩
end CacheFitImage.TwoMode
