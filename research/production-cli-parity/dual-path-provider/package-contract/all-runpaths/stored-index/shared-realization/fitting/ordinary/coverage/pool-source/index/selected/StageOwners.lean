import Owners
import IndexSource
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
namespace Staged

def owners (p : PoolSource.Plan) (src : ByteArray) (fmt : Format)
    (frame : (p.model src fmt).Frame) : E {os // ownedSectionSymbols (image p src)=.ok os} := do
  let m := p.model src fmt
  let scalar := (sparseInput src p.words).scalar fmt
  let ⟨obs,done⟩ ← getRead (StageOwners.ownersAt m.v fun schema base slot => scalar (schema.locate slot base))
  return ⟨obs,by
    rw [StageOwners.originalOwners,←show m.out=image p src from model_out,m.parsed frame]
    dsimp only [bind,Except.bind]
    rw [show m.out=image p src from model_out]
    simpa only [scalar,PoolIndex.sparse_eq,actualInput,Format.field] using done⟩

def combined {s : Start src raw force} (q : Second s) : PoolSource.Plan :=
  {s.plan with words := writes q.next s.plan.base.pool.size ++ s.plan.words}

theorem result_combined {s : Start src raw force} (q : Second s) :
    q.result = image (combined q) src := by
  simp only [Second.result,image,combined,emit,List.foldr_append]

def ownerAgreement {s : Start src raw force} (q : Second s) : E (PLift
    (ownedSectionSymbols (image s.plan src)=.ok s.plan.owners ∧
     ownedSectionSymbols q.result=.ok s.plan.owners)) := do
  let ⟨first,obs1⟩ ← owners s.plan src s.source.view.format s.frame
  let p := combined q
  let ⟨finalFrame⟩ ← (p.model src s.source.view.format).enroll
  let ⟨last,obs2⟩ ← owners p src s.source.view.format finalFrame
  let ⟨ok⟩ ← demand (first=s.plan.owners ∧ last=s.plan.owners) "allocated symbol meaning changed"
  return ⟨by rw [result_combined q]; exact ⟨obs1.trans (congrArg Except.ok ok.1),obs2.trans (congrArg Except.ok ok.2)⟩⟩
end Staged
