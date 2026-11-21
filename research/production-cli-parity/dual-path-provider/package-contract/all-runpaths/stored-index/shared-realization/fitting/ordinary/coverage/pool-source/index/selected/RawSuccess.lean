import StageOwners
import StageFresh
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
namespace Staged
deriving instance DecidableEq for ClassView.Section, Segment, LoadPages, View, PathNameRole, PathNameSource

def complete {s : Start src raw force} (q : Second s) : E (PLift (moveRawPool src s.source raw force=.ok q.result)) := do
  let ⟨middle,observed⟩ ← firstNames s
  let ⟨used⟩ ← demand (footprint middle=footprint q.fresh) "projected second planner reads differ"
  let ⟨first,last⟩ ← ownerAgreement q
  return ⟨by
    rw [q.atCaller first observed used]
    simp [finalOwners,last,need,pure,Except.pure,bind,Except.bind]⟩

def construct (src raw : ByteArray) (force : Bool) :
    E {out : ByteArray // ∃ source, pathNameSource src=.ok (some source) ∧ moveRawPool src source raw force=.ok out} := do
  let s ← start src raw force
  let q ← PoolIndex.enroll s
  let ⟨done⟩ ← complete q
  return ⟨q.result,s.source,s.original,done⟩
end Staged
