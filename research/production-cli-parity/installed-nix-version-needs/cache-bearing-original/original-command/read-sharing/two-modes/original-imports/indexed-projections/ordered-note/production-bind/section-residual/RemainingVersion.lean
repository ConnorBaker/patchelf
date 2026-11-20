import VersionPairs
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace CacheVersions

/-- Exactly the ordinary version check after removing two equal linked readings. -/
def runtimeCheck (src : ByteArray) (s : PathNameSource) (out : ByteArray) (t : PathNameSource) :
    Except String Unit := do
  if out == src then return
  let a ← s.worlds.mapM (worldRead src s.view)
  let b ← t.worlds.mapM (worldRead out t.view)
  compareReadings src s ([],a) out t ([],b) "retained version requirements changed"

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem check_runtime (l : sections src s.view = .ok ds) (r : sections out t.view = .ok ds) :
    check src s out t = runtimeCheck src s out t := by
  unfold check runtimeCheck
  split <;> first | rfl | skip
  have get (bs : ByteArray) (v : PathNameSource) (ok : sections bs v.view = .ok ds) :
      atSource bs v = (do return (ds, ← v.worlds.mapM (worldRead bs v.view))) := by
    unfold atSource
    rw [ok]
    rfl
  rw [get _ _ l,get _ _ r]
  cases a : s.worlds.mapM (worldRead src s.view) <;>
    cases b : t.worlds.mapM (worldRead out t.view) <;>
    simp only [bind,Except.bind,pure,Except.pure] <;> try rfl
  have pair (x y : List Requirements) : ((ds,x) == (ds,y)) = ((([] : List (List Demand)),x) == ([],y)) := by
    change ((ds == ds) && (x == y)) = (true && (x == y))
    simp
  simp only [compareReadings,pair]
  rfl

end CacheVersions
#print axioms CacheVersions.check_runtime
