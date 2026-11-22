import ScalarRole
import Patchelf.Elf.PrivateNeededSpelling
open Patchelf Elf ClassView StoredNeeded StoredMeaning

namespace SpellingRoles

abbrev E := Except String

def insist (p : Prop) [Decidable p] (message : String) : E (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error message

def nameAction (pairs : List Names) (r : Nat × Option ByteArray) :=
  (r.1, if r.1 == 1 then r.2.map (rename pairs) else r.2)

/-- Project only each chosen numeric referent, keeping the original order of tags. -/
def nextRows (src : ByteArray) (ws : Words) (f : Format) (area : Span)
    (xs : Array (Nat × Nat)) := xs.mapIdx fun i row => (row.1, field src ws f area i .value)

/-- Content through the first NUL is forced by the original cells and the licensed assignments. -/
def readAt (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) (name : ByteArray) :
    E (PLift ((StringTable.mk (pool.bytes (emit src ws))).lookup i = some name)) := do
  let point : Span := ⟨pool.pos+i,name.size+1⟩
  let ⟨room⟩ ← insist (i+name.size+1 ≤ pool.len) "requested text crosses its source pool"
  let ⟨bytes⟩ ← insist (PoolIndex.window src ws point = name.push 0) "source bytes do not provide the requested C string"
  let ⟨visible⟩ ← insist ((StringTable.findNullFrom name 0 0).getD name = name) "embedded NUL"
  have sub : (pool.bytes (emit src ws)).extract i (i+name.size+1)=point.bytes (emit src ws) := by
    simp only [Span.bytes,point,ByteArray.extract_extract]
    congr 1 <;> omega
  return ⟨(StringTable.lookup_of_stored_bytes _ _ _ (sub.trans ((PoolIndex.window_image ..).symm.trans bytes))).trans
    (congrArg some visible)⟩

def step (bytes : ByteArray) (row : Nat × Nat) (acc : PathStrings) : E (ForInStep PathStrings) := do
  let (tag,i) := row
  if pathStringTag tag then
    let name := (StringTable.mk bytes).lookup i
    need (name.isSome || tag == 15 || tag == 29) "invalid retained dynamic string"
    return .yield (acc.push (tag,name))
  return .yield acc

def run (bytes : ByteArray) (xs : List (Nat × Nat)) (acc : PathStrings) : E PathStrings :=
  forIn xs acc (step bytes)

private theorem run_eq (pool : ByteArray) (rs : Array (Nat × Nat)) :
    pathRoleStrings pool rs=run pool rs.toList #[] := by
  simp only [pathRoleStrings,run,bind_pure,Array.forIn_toList]
  congr 1

abbrev Result (l r : E PathStrings) (pairs : List Names) :=
  {a : PathStrings // l=.ok a ∧ r=.ok (a.map (nameAction pairs))}

def follow (src : ByteArray) (ws : Words) (pool : Span) (pairs : List Names) :
    (xs ys : List (Nat × Nat)) → (acc : PathStrings) →
    E (Result (run (pool.bytes src) xs acc) (run (pool.bytes (emit src ws)) ys (acc.map (nameAction pairs))) pairs)
  | [],[],acc => pure ⟨acc,rfl,rfl⟩
  | (t,i)::xs,(u,k)::ys,acc => do
    let ⟨same⟩ ← insist (u=t) "DYNAMIC tag changed"
    if ht : pathStringTag t then
      let ⟨name,old⟩ ← stored ((StringTable.mk (pool.bytes src)).lookup i)
      let expected := if t==1 then rename pairs name else name
      let ⟨fresh⟩ ← readAt src ws pool k expected
      let ⟨a,ha,hb⟩ ← follow src ws pool pairs xs ys (acc.push (t,some name))
      have eq : nameAction pairs (t,some name)=(t,some expected) := by
        simp only [nameAction,expected]; split <;> rfl
      return ⟨a,by simpa [run,step,List.forIn_cons,ht,old,need,bind,Except.bind,pure,Except.pure] using ha,
        by simpa [run,step,List.forIn_cons,same,ht,fresh,need,bind,Except.bind,pure,Except.pure,Array.map_push,eq] using hb⟩
    else
      let ⟨a,ha,hb⟩ ← follow src ws pool pairs xs ys acc
      return ⟨a,by simpa [run,step,List.forIn_cons,ht,bind,Except.bind,pure,Except.pure] using ha,
        by simpa [run,step,List.forIn_cons,same,ht,bind,Except.bind,pure,Except.pure] using hb⟩
  | _,_,_ => throw "DYNAMIC row count changed"

def strings (src : ByteArray) (ws : Words) (pool : Span) (pairs : List Names)
    (rs qs : Array (Nat × Nat)) :
    E (Result (pathRoleStrings (pool.bytes src) rs) (pathRoleStrings (pool.bytes (emit src ws)) qs) pairs) := do
  let ⟨r,l,h⟩ ← follow src ws pool pairs rs.toList qs.toList #[]
  return ⟨r,(run_eq ..).trans l,(run_eq ..).trans (by simpa using h)⟩

end SpellingRoles
