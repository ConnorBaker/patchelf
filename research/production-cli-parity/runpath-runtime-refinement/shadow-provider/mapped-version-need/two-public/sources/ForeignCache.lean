import Patchelf.Elf.NeededReplacement

namespace Patchelf.Research.NeededPublic
open Elf
open Elf.StoredNeeded

private def inspect (r : Except String α) : Except String {x // r = .ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e

/-- The production no-cache query itself records the source spans needed for its replay. -/
def cacheEvidence (src : ByteArray) (ws : Words) :
    Except String {ss : List ClassView.Span //
       (noRuntimeCache src.size).run src = .ok ((),ss) ∧
       (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),ss)} := do
  let ⟨((),ss),ok⟩ ← inspect ((noRuntimeCache src.size).run src)
  if lic : Licensed src ws ss then
    return ⟨ss,ok,by simpa only [emit_size] using
      (noRuntimeCache src.size).replay ok (fun _ h => emit_read lic h)⟩
  throw "planned word changes an elected cache observation"

end Patchelf.Research.NeededPublic
