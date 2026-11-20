import MipsPublication
import MipsNominal
namespace MipsRemoval
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded ClassView.MipsPrelude ClassView.DirectRelocations
structure Gates (src : ByteArray) (ws : Words) where
  cacheReads : List Span
  cache : (noRuntimeCache src.size).run src = .ok ((),cacheReads)
  cacheOut : (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),cacheReads)
  operands : retainRuntimeRelocations src (emit src ws) = .ok ()

private def read (q : Except String α) : Except String {x // q = .ok x} :=
  match q with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
deriving instance DecidableEq for Span
private def demand (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

/-- All reads and licenses consume only the original and its proposed word assignments. -/
def gates (src : ByteArray) (ws : Words) : Except String (Gates src ws) := do
  let ⟨v,header⟩ ← read (view src)
  let ⟨f,ff⟩ ← read (identify src)
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent source format"
  have hf : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨shape⟩ ← demand (Licensed src ws (DormantFrame.footprint src v.format)) "changed file view"
  let ⟨mach⟩ ← demand (v.format.field src v.format.header 0 .machine = 8) "expected MIPS"
  let extents := v.dynamicExtents src v.pht.pos
  let some d := extents[0]? | throw "missing nominal DYNAMIC"
  let ⟨dyn⟩ ← demand (extents = #[d] ∧ d.len ≠ 0) "requires one positive nominal DYNAMIC"
  let ⟨span,back⟩ ← read (v.backing src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨rows,entries⟩ ← read (v.format.rows src span)
  let ⟨sampled,seen⟩ ← read (v.observeRelocationRows src none rows sample)
  let ⟨lic⟩ ← demand (Licensed src ws (nominalReads v src span rows)) "changed nominal relocation support"
  let ⟨((),ss),cache⟩ ← read ((noRuntimeCache src.size).run src)
  let ⟨cacheLic⟩ ← demand (Licensed src ws ss) "changed cache support"
  return ⟨ss,cache,cache_after cache cacheLic,same_nominal v src ws d span rows header
    ((DormantFrame.view_emit_footprint src ws _ (hf ▸ ff) shape).trans header)
    mach dyn.1 dyn.2 back entries sampled seen lic⟩

end MipsRemoval
#print axioms MipsRemoval.gates
