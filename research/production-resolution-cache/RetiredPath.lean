import PathPublication
import OriginalFittingSource
import PathZero

namespace RetiredPath
open Editor Editor.Header Editor.ResolutionNote ElfTheory

/-- Requested path, residual note interpretation, original retired bytes and explicit byte subscribers. -/
abbrev Final (o : Removal.Original src) (mid out name : ByteArray) (force : Bool) (retired extra : List Area) :=
  PathTransport.Applied o mid out name force ∧
  (∀ a ∈ retired, a.bytes out = (⟨Array.replicate a.len 0⟩ : ByteArray)) ∧
  (∀ a ∈ extra, a.bytes out = a.bytes src)

def place? (o : Removal.Original src) (mid name : ByteArray) (force : Bool)
    (read : OccurrenceErase.interpret src = some m) (notes : state mid = OccurrenceErase.residual m)
    (roots : Option (PLift (PathTransport.OriginalReads o mid))) (retired extra : List Area)
    (zeros : ∀ a ∈ retired, a.bytes mid = (⟨Array.replicate a.len 0⟩ : ByteArray))
    (same : ∀ a ∈ extra, a.bytes mid = a.bytes src) : Option {out // Final o mid out name force retired extra} := do
  let ⟨out,result⟩ ← PathTransport.fittedKeepingAt? o mid name force read notes roots OriginalFitting.source? extra
  return ⟨out,result.1,by
    obtain ⟨s,rfl⟩ := result.2.1
    exact fun a mem => (PathZero.keeps s a (zeros a mem)).trans (zeros a mem),
    fun a mem => (result.2.2 a mem).trans (same a mem)⟩

end RetiredPath
