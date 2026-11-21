import Owners
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded PoolIndex I386Image

namespace SingleSource
def Project.complete (q : Project src raw force) :
    Except String (PLift (Single.moveRawPool src q.s raw force = .ok (image q.p src))) := do
  let m := q.p.model src q.s.view.format
  let scalar := (sparseInput src q.p.words).scalar m.format
  let ⟨os,observed⟩ ← getRead (ownersAt m.v fun schema base slot => scalar (schema.locate slot base))
  let ⟨same⟩ ← demand (os=q.p.owners) "source selected owner displacements changed"
  have owners : ownedSectionSymbols (image q.p src) = .ok q.p.owners := by
    rw [originalOwners,←show m.out=image q.p src from model_out,m.parsed q.frame]
    dsimp only [bind,Except.bind]
    rw [←same,show m.out=image q.p src from model_out]
    simpa only [scalar,sparse_eq,actualInput,Format.field] using observed
  return ⟨by rw [q.reached]; simp [finalOwner,owners,need,pure,bind,Except.pure,Except.bind]⟩
end SingleSource
