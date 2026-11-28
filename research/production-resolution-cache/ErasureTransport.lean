import SharedRealization

namespace ErasureTransport
open Editor Editor.Header Editor.ResolutionNote ElfTheory OccurrenceErase ResidualFile SharedRealization

/-- An alternate representation can install the certified claims in any write order.
The queries it serves are evaluated in the source certificate, not on its output. -/
theorem transport (r : Result src extra policy) (out : ByteArray) (size : out.size = src.size)
    (paid : ∀ x ∈ r.plan.claims src, x.1.bytes out = x.2) :
    remaining src = some (state out) := by
  have raw := answer_sound _ _ out paid r.sufficient.2
  have same : state out = residual r.source.meaning := by
    change (noteState out.size).run out = _
    rw [size]
    exact raw
  simp [remaining,r.source.read,same]

end ErasureTransport
