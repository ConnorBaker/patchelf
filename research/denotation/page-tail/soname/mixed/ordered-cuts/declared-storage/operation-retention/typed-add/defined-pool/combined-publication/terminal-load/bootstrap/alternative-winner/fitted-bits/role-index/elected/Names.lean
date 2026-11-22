import StringReads
import All
import PlanRefs
import Patchelf.Elf.SourceInsertion.AssignedSlice
import Patchelf.Elf.SourceInsertion.Frame
open Patchelf Elf ClassView StoredNeeded Research.VerdefPath
namespace IndexedNames
abbrev E := Except String
abbrev Rows := Array (Nat × Nat)
def needP (p : Prop) [Decidable p] (why : String) : E (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def sizeOfPool (src : ByteArray) (pool : Span) (h : pool.pos+pool.len ≤ src.size) :
    (pool.bytes src).size = pool.len := by simp [Span.bytes,ByteArray.size_extract]; omega

/-- A retained occurrence supplies exactly its original byte window through its first NUL. -/
def retained (src : ByteArray) (ws : Words) (pool : Span) (i : Nat)
    (fit : pool.pos+pool.len ≤ src.size) :
    E (PLift (((StringTable.mk (pool.bytes (emit src ws))).lookup i) =
         (StringTable.mk (pool.bytes src)).lookup i ∧ ((StringTable.mk (pool.bytes src)).lookup i).isSome)) := do
  let ⟨some name,h⟩ ← marked (pure ((StringTable.mk (pool.bytes src)).lookup i) : Except String _) | throw "unreadable retained dynamic name"
  have h : (StringTable.mk (pool.bytes src)).lookup i = some name := Except.ok.inj h
  let s := Span.mk (pool.pos+i) (name.size+1)
  let ⟨rights⟩ ← needP (Licensed src ws [s]) "retained string crosses an incompatible write"
  have bounds : i+name.size < pool.len := by simpa only [sizeOfPool _ _ fit] using (lookup_support h).1
  have outFit : pool.pos+pool.len ≤ (emit src ws).size := by simpa using fit
  have same := emit_read rights (List.mem_singleton_self _)
  have next : ((StringTable.mk (pool.bytes (emit src ws))).lookup i) = some name :=
    lookup_replay h (by rw [sizeOfPool _ _ outFit]; omega) (fun j lo hi => by
      rw [pool_byte pool outFit _ (by omega),pool_byte pool fit _ (by omega)]
      have eq := s.byte_congr same (by dsimp [s]; omega) emit_size (j-i) (by dsimp [s]; omega)
      simpa [s,Nat.add_assoc,Nat.add_sub_of_le lo] using eq)
  return ⟨by simp [h,next]⟩

def requested (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) (raw : ByteArray)
    (fit : pool.pos+pool.len ≤ src.size) :
    E (PLift ((StringTable.mk (pool.bytes (emit src ws))).lookup i =
      some ((StringTable.findNullFrom raw 0 0).getD raw))) := do
  let ⟨inside⟩ ← needP (i+raw.size+1 ≤ pool.len) "request exceeds elected pool"
  let s := Span.mk (pool.pos+i) (raw.size+1)
  have room : s.pos+s.len ≤ src.size := by dsimp [s]; omega
  let ⟨stored⟩ ← needP (ModeVersions.assignedWindow src ws s room = raw.push 0) "requested first-NUL bytes absent"
  return ⟨StringTable.lookup_of_stored_bytes _ _ _ (by
    rw [← ModeVersions.window_eq] at stored
    simpa [Span.bytes,s,ByteArray.extract_extract,Nat.min_eq_left (show i+(raw.size+1) ≤ pool.len by omega),Nat.add_assoc] using stored)⟩

def row (tag : Nat) (r : Nat × Nat) := if pathTag r.1 then (tag,r.2) else r

def want (old raw : ByteArray) (tag : Nat) (r : Nat × Nat) : Option (Nat × Option ByteArray) :=
  if pathTag r.1 then some (tag, some ((StringTable.findNullFrom raw 0 0).getD raw))
  else VersionSupport.PlanName.ref old r

private theorem filterSame {xs : List α} {f g : α → Option β} (same : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons,same x (by simp),ih (fun i hi => same i (by simp [hi]))]

def role (src : ByteArray) (ws : Words) (pool : Span) (rows : Rows) (raw : ByteArray) (tag : Nat)
    (fit : pool.pos+pool.len ≤ src.size) (mode : tag = 15 ∨ tag = 29) :
    E (PLift (pathRoleStrings (pool.bytes (emit src ws)) (rows.map (row tag)) =
      .ok ((rows.toList.filterMap (want (pool.bytes src) raw tag)).toArray))) := do
  let old := pool.bytes src
  let fresh := pool.bytes (emit src ws)
  let test (r : Nat × Nat) : E (PLift (VersionSupport.PlanName.Well fresh (row tag r) ∧
      VersionSupport.PlanName.ref fresh (row tag r) = want old raw tag r)) := do
    if path : pathTag r.1 then
      let ⟨next⟩ ← requested src ws pool r.2 raw fit
      return ⟨by rcases mode with rfl|rfl <;> simp [VersionSupport.PlanName.Well,VersionSupport.PlanName.ref,
        fresh,row,want,path,pathStringTag,next]⟩
    else if yes : pathStringTag r.1 then
      let ⟨next,good⟩ ← retained src ws pool r.2 fit
      return ⟨by simp [VersionSupport.PlanName.Well,VersionSupport.PlanName.ref,
        row,want,path,yes,fresh,old,next,good]⟩
    else
      return ⟨by simp [VersionSupport.PlanName.Well,VersionSupport.PlanName.ref,row,want,path,yes]⟩
  let ⟨facts⟩ ← VersionSupport.allFacts test rows.toList
  have well : ∀ r ∈ rows.map (row tag), VersionSupport.PlanName.Well fresh r := by
    intro r mem
    obtain ⟨v,h,rfl⟩ := Array.mem_map.mp mem
    exact (facts v (by simpa using h)).1
  return ⟨by
    rw [VersionSupport.PlanName.refs well]
    congr 2
    simp only [Array.toList_map,List.filterMap_map]
    exact filterSame (fun r hr => (facts r hr).2)⟩
end IndexedNames
#print axioms IndexedNames.role
