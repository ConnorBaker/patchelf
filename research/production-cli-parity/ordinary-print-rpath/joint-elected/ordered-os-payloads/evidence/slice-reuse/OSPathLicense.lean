import OSPathFrame
import SonameProjection
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded Patchelf.Research.Soname
def qualifyPayloadFrame (v : View) (src : ByteArray) (ws : Words) (header : view src = .ok v) :
    Except String (PLift (∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src ws) = .ok b ∧
      (a == b) = true ∧ (b == a) = true)) := do
  let ⟨f,original⟩ ← marked (identify src)
  let ⟨headerFrame⟩ ← demand (Licensed src ws (DormantFrame.footprint src f)) "changed view support"
  let ⟨licensed⟩ ← demand (Licensed src ws (payloadSpans v)) "unavailable OS-specific program payload"
  return ⟨payloads_frame v src ws header
    ((DormantFrame.view_emit_footprint src ws f original headerFrame).trans header) licensed⟩

theorem payloads_of_qualified (q : (qualifyPayloadFrame v src ws h).isOk = true) :
    ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src ws) = .ok b ∧
      (a == b) = true ∧ (b == a) = true := by
  cases e : qualifyPayloadFrame v src ws h with
  | ok p => exact p.down
  | error => simp [e,Except.isOk,Except.toBool] at q
end Patchelf.Elf.ClassView.StoredRunpath
