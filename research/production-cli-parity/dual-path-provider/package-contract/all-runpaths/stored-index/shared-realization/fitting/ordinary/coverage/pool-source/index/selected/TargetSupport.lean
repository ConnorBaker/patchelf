import RawSuccess
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
namespace Staged

def acceptedNames {s : Start src raw force} (q : Second s) :
    E {target // pathNameSource q.result=.ok (some target) ∧ supported target true=true} := do
  let ⟨found⟩ ← demand (q.next.reads.any (fun span => decide (span=s.plan.area))=true) "copied pool has no stage-two reader"
  have inFrame : s.plan.area ∈ q.next.reads := by
    obtain ⟨span,inList,eq⟩ := List.any_eq_true.mp found
    exact of_decide_eq_true eq ▸ inList
  let p := combined q
  let m := p.model src s.source.view.format
  let ⟨frame⟩ ← m.enroll
  have written := emit_read (license_eq.mp q.license) inFrame
  have wire : s.plan.area.bytes (image p src)=copied s.plan raw := by
    rw [←result_combined q]
    exact written.trans s.first.wire
  let ⟨target,reopen⟩ ← readNames (file src p.words s.plan.area (copied s.plan raw)) m.v m.format
    (file_eq wire) (stageView p frame)
  let ⟨ok⟩ ← demand (supported target true=true) "cleanup target uses unsupported DYNAMIC tag"
  return ⟨target,(result_combined q) ▸ reopen,ok⟩

/-- The normal forced-path fallback checks both acquisitions and supports around
the real raw move, then enters moved-pool cleanup. -/
def toCleanup (src raw : ByteArray) : E {out : ByteArray // ∃ before after,
    pathNameSource src=.ok (some before) ∧ supported before true=true ∧
    moveRawPool src before raw true=.ok out ∧ pathNameSource out=.ok (some after) ∧ supported after true=true} := do
  let s ← start src raw true
  let ⟨allowed⟩ ← demand (supported s.source true=true) "cleanup source uses unsupported DYNAMIC tag"
  let q ← PoolIndex.enroll s
  let ⟨moved⟩ ← complete q
  let ⟨target,saw,ok⟩ ← acceptedNames q
  return ⟨q.result,s.source,target,s.original,allowed,moved,saw,ok⟩
end Staged
