import BackedRuntime
open Patchelf.Elf ClassView StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects.Independent
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def pairs (src : ByteArray) (image : Image dst t) (old new : View) (left right : List LoadPages) (ownerCopy : OwnerCallback src t) :
    (as bs : List ObjectLocation) → Except String (PLift
      (objectValues old src left as = objectValues new dst right bs))
  | [],[] => pure ⟨rfl⟩
  | a::as,b::bs => do
    let ⟨head⟩ ← pair src image old new left right a b ownerCopy
    let ⟨tail⟩ ← pairs src image old new left right ownerCopy as bs
    return ⟨by
      dsimp only [single] at head
      unfold objectValues at tail ⊢
      simp only [List.mapM_cons]
      rw [head,tail]⟩
  | _,_ => throw "different projected object cardinality"


def files (src : ByteArray) (image : Image dst t) (v : View) (ownerCopy : OwnerCallback src t) :
    (as bs : List ObjectLocation) → Except String (PLift (fileValues src as = fileValues dst bs))
  | [],[] => pure ⟨rfl⟩
  | a::as,b::bs => do
    let f ← filePair src image v a b ownerCopy
    let ⟨tail⟩ ← files src image v ownerCopy as bs
    return ⟨by
      simp only [fileValues,List.map_cons] at tail ⊢
      simp only [f.aFile,f.bFile,Option.map_some,f.ids.1,f.ids.2,f.bytes,tail]⟩
  | _,_ => throw "different object file cardinality"
attribute [local irreducible] objectValues MappedPathSet.runtimeObjectValues pairs runtimeEmpty

def rolePairs (src : ByteArray) (image : Image dst model) (s t : PathNameSource) (as bs : List ObjectLocation)
    (left right : List PathNameRole) (ownerCopy : OwnerCallback src model) : Except String (PLift
      (left.mapM (roleValue src s as) = right.mapM (roleValue dst t bs))) :=
  mapPairs (roleValue src s as) (roleValue dst t bs) (fun a b => do
    let ⟨declared⟩ ← pairs src image s.view t.view a.layers b.layers ownerCopy as bs
    let ⟨actual⟩ ← runtimeEmpty src image s t a b
    return ⟨by simp only [roleValue,declared,actual]⟩) left right

def worldPairs (src : ByteArray) (image : Image dst model) (s t : PathNameSource) (as bs : List ObjectLocation)
    (left right : List (Nat × List PathNameRole)) (ownerCopy : OwnerCallback src model) : Except String (PLift
      (left.mapM (worldValues src s as) = right.mapM (worldValues dst t bs))) :=
  mapPairs (worldValues src s as) (worldValues dst t bs) (fun a b => do
    let ⟨page⟩ ← ensure (a.1 = b.1) "different projected object page world"
    let ⟨roles⟩ ← rolePairs src image s t as bs a.2 b.2 ownerCopy
    return ⟨by simp only [worldValues,roles,page]⟩) left right


def retained (src : ByteArray) (image : Image dst model)
    (s t : PathNameSource) (new : Nominal dst t)
    (ownerCopy : OwnerCallback src model := sectionCopy src model) : Except String (Retained src dst s t) := do
  let ⟨objects,read⟩ ← marked (MappedPathSet.pathObjects src s)
  let ⟨fits⟩ ← VersionSupport.allFacts (P := fun obj : ObjectLocation => obj.file.all (·.within src.size) = true)
    (fun obj => ensure (obj.file.all (·.within src.size) = true) "original object beyond file") objects
  let ⟨fileReads⟩ ← files src image s.view ownerCopy objects new.objects
  let ⟨markers⟩ ← ensure (MappedPathSet.structuredObjects src s = new.marked) "changed structured object IDs"
  have linked : linkedValues src s objects = linkedValues dst t new.objects := by
    simp only [linkedValues,fileReads,markers,new.markRead]
  let ⟨worlds⟩ ← worldPairs src image s t objects new.objects s.worlds t.worlds ownerCopy
  have same := joined src dst s t objects new.objects read new.read fits new.fits linked worlds
  let ⟨value,original⟩ ← marked (MappedPathSet.initialObjectsAt src s)
  return ⟨value,original,same.symm.trans original,by simp [MappedPathSet.retainObjectValues,pure,Except.pure]⟩
end FixedOrigin.Objects.Independent
#print axioms FixedOrigin.Objects.Independent.retained
