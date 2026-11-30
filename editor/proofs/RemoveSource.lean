import FittingNames
import WheelStage
import Editor.ResolutionCache
open Editor Header Dynamic FileReading Wheel
open ElfTheory Removal
open private Image Image.names Image.dynamicObjects Image.objectValues image from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace PathRemoval
private abbrev tags (ns : Names) := ns.filter (fun r => r.1 == 15 || r.1 == 29)

def objectValues (b : ByteArray) := image b >>= (Image.dynamicObjects · b)

structure Plan (src : ByteArray) where
  writes : Writes
  oldPool : Entry
  result : ResolutionCache.removePaths src = .ok (emit src writes)
  package : ∃ p : FilterResult src .paths, p.Published (emit src writes)
  named : ∃ ns, pathNames? (emit src writes) = .ok (some ns) ∧ tags ns = []
  original : Section.namedEntry src ".dynstr".toByteArray = .ok oldPool
  kept : oldPool.file.bytes (emit src writes) = oldPool.file.bytes src
  objects : objectValues src = objectValues (emit src writes)

/-- Authorize the shared removal, then project the file-specific readers through its original write windows. -/
def retained (src : ByteArray) : Option (Plan src) := do
  let ⟨⟨none,[]⟩,clear⟩ ← acquire (ResolutionNote.inspect src) | none
  let ⟨p,win⟩ ← (filterPlan? src .paths).attach
  let ws : Writes := if p.after == p.input.rows then [] else [(p.input.root.named.file.pos,p.raw)]
  have chosen : filter? src .paths = some (emit src ws) := by
    simp only [filter?,win,Option.map_some]
    unfold ws
    split <;> rfl
  have result : ResolutionCache.removePaths src = .ok (emit src ws) := by
    change (CachedReplacement.removePaths? src).elim _ _ = _
    rw [CachedReplacement.removePaths_uncached clear,chosen]
    rfl
  have pub : p.Published (emit src ws) := by
    obtain ⟨_,hit,h⟩ := p.publishes win
    cases Option.some.inj (hit.symm.trans chosen); exact h
  let ⟨v,initial⟩ ← acquire (image src)
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨ns,_⟩ ← acquire (Image.names fresh)
  let ⟨noTags⟩ ← verified (tags ns = [])
  let ⟨_,after,_⟩ ← FitPath.fittingNames src ws fresh ns .empty geom
  let ⟨pool,original⟩ ← acquire (Section.namedEntry src ".dynstr".toByteArray)
  let ⟨held,room⟩ ← verified (preserves src [pool.file] ws = true ∧ pool.file.stop ≤ src.size)
  let ⟨os,old⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨seen⟩ ← verified (((View.schedule src ws).run (Image.objectValues fresh).run).toOption = some os)
  have final : Image.dynamicObjects fresh (emit src ws) = .ok os := by
    simpa only [View.schedule_eq,View.run_source,Image.dynamicObjects] using okOfSome seen
  return ⟨ws,pool,result,⟨p,pub⟩,⟨ns,after,noTags⟩,original,
    OldStorage.emit_keeps src ws _ _ held (by simp) room,by simp [objectValues,initial,geom,old,final,bind,Except.bind]⟩
end PathRemoval
