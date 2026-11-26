import DedicatedPathRoots
import OriginalFittingSource

namespace DedicatedPath
open ElfTheory

/-- Solve the path request from the dedicated erasure certificate and the
    existing fitting slot. The ordinary composition selects these exact bytes. -/
def set? (src name : ByteArray) (force := false) :
    Option {out // ∃ o : Removal.Original src, PathTransport.Result o out name force} := do
  let c ← DedicatedSource.certify? src
  let o ← Removal.original? src
  let ⟨out,result⟩ ← PathTransport.fitted? o name force c.read c.bound c.sufficient
    (roots := DedicatedPathRoots.receipt? o c) (selectSlot := OriginalFitting.source?)
  return ⟨out,o,result⟩

end DedicatedPath
