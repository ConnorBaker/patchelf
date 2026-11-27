import DedicatedPathRoots
import DedicatedRealization
import RetiredPath

namespace DedicatedPath
open ElfTheory

/-- Derive the erased file from the original resources and solve the path at
    that exact file. The result carries both the elected erasure and its path semantics. -/
def set? (src name : ByteArray) (force := false) (policy := DedicatedRealization.Retirement.named) :
    Option {out // ∃ (c : DedicatedRealization.Result src [] policy) (o : Removal.Original src),
      DedicatedRealization.derive? src [] policy = some c ∧ PathTransport.Applied o c.out out name force ∧
      ∀ a ∈ DedicatedRealization.backings policy src c.sectionRow c.program,
        a.bytes out = DedicatedDirectory.blankBytes a.len} := do
  let ⟨c,source⟩ ← (DedicatedRealization.derive? src [] policy).attach
  let o ← Removal.original? src
  let roots := DedicatedPathRoots.receipt? o c.meaning c.plan c.sufficient.1
  let ⟨out,result⟩ ← RetiredPath.place? o c.out name force c.read c.fresh roots _ [] (fun _ mem => c.clears mem) (by simp)
  return ⟨out,c,o,source,result.1,result.2.1⟩

end DedicatedPath
