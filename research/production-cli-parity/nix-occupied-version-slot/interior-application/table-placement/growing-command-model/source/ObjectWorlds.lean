import RuntimeObjects
import PairTraversal
open Patchelf.Elf ClassView StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects
attribute [local irreducible] objectValues MappedPathSet.runtimeObjectValues pairs runtimeEmpty

def roleValue (src : ByteArray) (s : PathNameSource) (objects : List ObjectLocation) (r : PathNameRole) := do
  let declared ← objectValues s.view src r.layers objects
  let actual ← MappedPathSet.runtimeObjectValues src s r
  pure (declared,actual)

def rolePairs (src : ByteArray) (q : Output dst) (s t : PathNameSource) (as bs : List ObjectLocation)
    (left right : List PathNameRole) : Except String (PLift
      (left.mapM (roleValue src s as) = right.mapM (roleValue dst t bs))) :=
  mapPairs (roleValue src s as) (roleValue dst t bs) (fun a b => do
    let ⟨declared⟩ ← pairs src q s.view t.view a.layers b.layers as bs
    let ⟨actual⟩ ← runtimeEmpty src q s t a b
    return ⟨by simp only [roleValue,declared,actual]⟩) left right

def worldValues (src : ByteArray) (s : PathNameSource) (objects : List ObjectLocation)
    (w : Nat × List PathNameRole) := do
  let values ← w.2.mapM (roleValue src s objects)
  pure (w.1,values)

def worldPairs (src : ByteArray) (q : Output dst) (s t : PathNameSource) (as bs : List ObjectLocation)
    (left right : List (Nat × List PathNameRole)) : Except String (PLift
      (left.mapM (worldValues src s as) = right.mapM (worldValues dst t bs))) :=
  mapPairs (worldValues src s as) (worldValues dst t bs) (fun a b => do
    let ⟨page⟩ ← ensure (a.1 = b.1) "different projected object page world"
    let ⟨roles⟩ ← rolePairs src q s t as bs a.2 b.2
    return ⟨by simp only [worldValues,roles,page]⟩) left right

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.worldPairs
