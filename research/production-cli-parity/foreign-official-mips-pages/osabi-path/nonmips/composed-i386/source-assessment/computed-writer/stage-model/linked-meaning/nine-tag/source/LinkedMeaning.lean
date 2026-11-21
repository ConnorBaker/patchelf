import ReadPlan
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image
namespace PoolAppend

/-- The allocator reads four tags and the full counted operand. -/
def Prepared.finishedNames (o : Source src text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) :
    Except String (PLift (
      (q.stage.model o).v.dynamicStrings (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)) ∧
      runtimeStrings (q.stage.model o).v (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)) ∧
      requestedCString (q.stage.model o).out (o.move.file.pos+o.pool.file.len) text=.ok (InterpSection.visible text))) := do
  let plan ← q.readPlan o s stringRefTag
  let ⟨source⟩ ← demand (plan.refs=q.refs) "staged source strings differ from prepared reader"
  return ⟨source ▸ plan.linked,source ▸ plan.runtime,by
    rw [←(q.poolEnd o).1]
    apply request_at
    · rfl
    · exact (q.stage.model o).payload s.frame⟩
end PoolAppend
#print axioms PoolAppend.Prepared.finishedNames
