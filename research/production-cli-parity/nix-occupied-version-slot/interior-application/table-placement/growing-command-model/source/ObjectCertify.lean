import ObjectMeaning
open Patchelf.Elf ClassView StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def certify (src : ByteArray) (q : Output dst) (s t : PathNameSource) (new : Nominal dst t) :
    Except String (PLift (MappedPathSet.initialObjectsAt src s = MappedPathSet.initialObjectsAt dst t)) := do
  let ⟨objects,read⟩ ← marked (MappedPathSet.pathObjects src s)
  let ⟨fits⟩ ← VersionSupport.allFacts (P := fun obj : ObjectLocation => obj.file.all (·.within src.size) = true)
    (fun obj => ensure (obj.file.all (·.within src.size) = true) "original object beyond file") objects
  let ⟨newFiles,newRead⟩ ← Output.files q new.objects
  let before := linkedValues src s objects
  let after := newFiles ++ new.marked.map (fun (i,j) => (i,j,none))
  let ⟨same⟩ ← ensure (after = before) "changed projected declared object identity or bytes"
  have linked : linkedValues src s objects = linkedValues dst t new.objects := by
    unfold linkedValues
    rw [newRead,new.markRead]
    exact same.symm
  let ⟨worlds⟩ ← worldPairs src q s t objects new.objects s.worlds t.worlds
  return ⟨joined src dst s t objects new.objects read new.read fits new.fits linked worlds⟩

structure Retained (src dst : ByteArray) (s t : PathNameSource) where
  value : MappedPathSet.InitialObjectMeaning
  original : MappedPathSet.initialObjectsAt src s = .ok value
  emitted : MappedPathSet.initialObjectsAt dst t = .ok value
  guard : MappedPathSet.retainObjectValues src dst value value = .ok ()

def retained (src : ByteArray) (q : Output dst) (s t : PathNameSource) (new : Nominal dst t) :
    Except String (Retained src dst s t) := do
  let ⟨same⟩ ← certify src q s t new
  let ⟨value,read⟩ ← marked (MappedPathSet.initialObjectsAt src s)
  return ⟨value,read,same.symm.trans read,by simp [MappedPathSet.retainObjectValues,pure,Except.pure]⟩

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.retained

namespace FixedOrigin.Objects
open Patchelf.Elf ClassView

theorem Retained.normal (r : Retained src dst s t)
    (before : pathNameSource src = .ok (some s)) (after : pathNameSource dst = .ok (some t)) :
    MappedPathSet.initialObjects src = .ok r.value ∧
    MappedPathSet.initialObjects dst = .ok r.value ∧
    MappedPathSet.retainObjectValues src dst r.value r.value = .ok () := by
  simp only [MappedPathSet.initialObjects,before,after,bind,Except.bind,r.original,r.emitted]
  exact ⟨True.intro,True.intro,r.guard⟩
end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.Retained.normal
