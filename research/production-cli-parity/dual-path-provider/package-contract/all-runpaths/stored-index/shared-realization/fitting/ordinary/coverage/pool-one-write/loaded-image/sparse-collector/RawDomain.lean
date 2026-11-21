import DomainLaw
import RawBridge
open Patchelf Elf ClassView ObjectBlocks

/-- Exactly when the production kernel returns the initial value of a requested object. -/
theorem ObjectDomain.rawOnOriginal (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    (objectPayload v src ls s).isOk = true ↔
      s.pos+s.len ≤ 256^v.format.word ∧ ∀ y, s.pos ≤ y → y < s.pos+s.len → ObjectDomain.Readable ls src.size y := by
  rw [raw]
  have eq (r : Except String BlockMap) : ((Prod.mk s.len) <$> r).isOk = r.isOk := by cases r <;> rfl
  rw [eq]
  exact ObjectDomain.onOriginal v src ls s (rawConsumer s.len)
#print axioms ObjectDomain.rawOnOriginal
