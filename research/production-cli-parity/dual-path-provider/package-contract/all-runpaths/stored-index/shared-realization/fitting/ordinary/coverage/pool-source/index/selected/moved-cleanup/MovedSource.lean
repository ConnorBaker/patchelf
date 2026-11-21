import RawSuccess
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
open Staged
namespace Moved

structure Context {s : Start src raw force} (q : Second s) where
  target : PathNameSource
  seen : pathNameSource q.result=.ok (some target)
  allowed : supported target true=true
  frame : ((combined q).model src s.source.view.format).Frame
  wire : s.plan.area.bytes (image (combined q) src)=copied s.plan raw

def context {s : Start src raw force} (q : Second s) :
    E (Context q) := do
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
  return ⟨target,(result_combined q) ▸ reopen,ok,frame,wire⟩

end Moved
