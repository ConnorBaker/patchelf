import CacheObjectTables
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
open VersionSupport
namespace CacheObject

def candidate (src : ByteArray) (ws : Words) (s : PathNameSource) (v : View) : Except String PathNameSource := do
  let worlds ← phtWorlds v (fun i => field src ws v.format v.format.program (v.phBase i)) .both
  let projected ← s.worlds.mapM fun (page,rs) => do
    let some (_,layers,origins) := worlds.find? (fun w => w.1 == page) | throw "original object page outside projected program worlds"
    need (origins.length == rs.length) "acquired object world count differs"
    return (page, rs.map fun r => {r with layers})
  return {s with view := v, worlds := projected}

def fileOrigin (src : ByteArray) (ws : Words) (v u : View) (ol nl : List LoadPages) (addr len : Nat)
    (one : (a : Span) → Except String (PLift (physical src ws a))) :
    Except String (FileOrigin src ws v u ol nl addr len) := do
  let ⟨area,old⟩ ← marked (v.runtimeOrigin (some ol) src addr len)
  let ⟨next,fresh⟩ ← marked (u.runtimeOrigin (some nl) src addr len)
  if h : next = area then
    let ⟨keep⟩ ← one area
    return ⟨area,old,h ▸ fresh,keep⟩
  else throw "projected object has a different physical origin"

def payload (src : ByteArray) (ws : Words) (v u : View) (ol nl : List LoadPages) (a : Span)
    (one : (a : Span) → Except String (PLift (physical src ws a))) :
    Except String (PLift (Payload src ws v u ol nl a)) := do
  if hz : zeroAt ol a = zeroAt nl a then
    if old : zeroAt ol a = false then
      let h ← fileOrigin src ws v u ol nl a.pos a.len one
      return ⟨hz,fun _ => ⟨h⟩⟩
    else return ⟨hz,fun no => (old no).elim⟩
  else throw "projected object zero-fill differs"

def adjust (n i : Nat) := if i > n then i-1 else i

structure LocationPlan (src : ByteArray) (ws : Words) (n : Nat) (s u : PathNameSource) where
  objects : List ObjectLocation
  old : MappedPathSet.pathObjects src s = .ok objects
  fileReads : ∀ o ∈ objects, ∀ a, o.file = some a → physical src ws a
  fresh : ∀ t, t.view = u.view → t.linked.map (·.extent) = u.linked.map (·.extent) →
    extents t = extents u → MappedPathSet.pathObjects (emit src ws) t = .ok (objects.map (relocate n)) ∧
    MappedPathSet.structuredObjects (emit src ws) t = (MappedPathSet.structuredObjects src s).map (fun x => (adjust n x.1,x.2))

def locations (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (n : Nat) (s u : PathNameSource)
    (one : (a : Span) → Except String (PLift (physical src ws a))) :
    Except String (LocationPlan src ws n s u) := do
  let m := metadataImage src ws u.view
  let ⟨frame⟩ ← metaFacts src ws u.view
  let ⟨os,old⟩ ← marked (MappedPathSet.pathObjects src s)
  let ⟨next,seen⟩ ← marked (MappedPathSet.pathObjects m u)
  if h : next = os.map (relocate n) ∧ MappedPathSet.structuredObjects m u =
      (MappedPathSet.structuredObjects src s).map (fun x => (adjust n x.1,x.2)) then
    let ⟨files⟩ ← objectFileSource src ws os one
    return ⟨os,old,files,fun t view linked worlds => by
      obtain ⟨l,r⟩ := frame.locations valid t view linked worlds
      exact ⟨l.trans (seen.trans (congrArg Except.ok h.1)),r.trans h.2⟩⟩
  else throw "projected declared object table, ordinal, extent or symbolic owner differs"
end CacheObject
