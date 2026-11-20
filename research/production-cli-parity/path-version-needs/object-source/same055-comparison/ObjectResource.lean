import ObjectJoin
import ObjectPayloadCertify
import Certify
import SonameProjection
open Patchelf.Elf ClassView StoredNeeded Patchelf.Research.Soname
namespace VersionSupport
set_option maxRecDepth 4096

def objectMetadata (src : ByteArray) (ws : Words) (v : View) :
    Except String (PLift (ObjectMetaFrame src ws v)) := do
  let ⟨headers⟩ ← demand (Licensed src ws [v.sht]) "changed object section metadata"
  let ⟨shape⟩ ← demand (v.sections.size*v.format.sectionTable.size ≤ v.sht.len) "short object section metadata"
  let ⟨tables⟩ ← demand (∀ p ∈ v.sections.zipIdx.toList,
    p.1.kind = 2 ∨ p.1.kind = 11 → Licensed src ws [p.1.file]) "changed object symbol metadata"
  return ⟨⟨headers,shape,fun tab i hp kind => tables (tab,i) (by simpa only [Array.mem_toList_iff] using hp) kind⟩⟩


def objectFileSource (src : ByteArray) (ws : Words) (objects : List ObjectLocation)
    (one : (s : Span) → Except String (PLift (physical src ws s))) :
    Except String (PLift (∀ obj ∈ objects, ∀ area, obj.file = some area → physical src ws area)) :=
  allFacts (fun obj => do
    match h : obj.file with
    | none => return ⟨fun area eq => by simp at eq⟩
    | some area =>
      let ⟨keep⟩ ← one area
      return ⟨fun other eq => by
        obtain rfl := Option.some.inj eq
        exact keep⟩) objects

def objectRoleSource (src : ByteArray) (ws : Words) (s : PathNameSource)
    (objects : List ObjectLocation) (role : PathNameRole)
    (one : (s : Span) → Except String (PLift (physical src ws s))) :
    Except String (PLift (ObjectRoleFrame src ws s objects role)) := do
  let ⟨declared⟩ ← allFacts (fun obj => payloadFrameSource src ws s.view role.layers obj.memory one) objects
  let ⟨addr,found⟩ ← marked (dynamicValue role.rows 6 "ambiguous object symbols" "missing object symbols")
  let ⟨symbols⟩ ← virtualFrame src ws s.view role.layers addr
    ((role.symbols.foldl (fun n names => max n names.size) 0)*s.view.format.symbol.size) one
  let ⟨actual,read⟩ ← marked (MappedPathSet.runtimeObjects src s role)
  let ⟨runtime⟩ ← payloadResource src ws s.view role.layers actual one
  return ⟨⟨declared,fun a eq => by
      obtain rfl := Except.ok.inj (eq.symm.trans found)
      exact symbols,
    fun rs eq => by
      obtain rfl := Except.ok.inj (eq.symm.trans read)
      exact runtime⟩⟩

abbrev ObjectMeaning := List (Nat × Nat × Option ByteArray) ×
  List (Nat × List (List ObjectValue × List ObjectValue))

def objSource (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String {old : ObjectMeaning //
      MappedPathSet.initialObjectsAt src s = .ok old ∧
      ∀ t, t.view = s.view → t.linked.map (·.extent) = s.linked.map (·.extent) →
        objectWorldKeys t = objectWorldKeys s →
        MappedPathSet.initialObjectsAt (emit src ws) t = .ok old} := do
  let one := fun area => demand (Licensed src ws [area]) "unlicensed original version read"
  let ⟨metadata⟩ ← objectMetadata src ws s.view
  let ⟨raw,read⟩ ← marked (objectLocationsWith s.view src (256^s.view.format.word) false (MappedPathSet.structuredObject src s))
  let objects := raw.filter (·.file.isSome)
  let ⟨files⟩ ← objectFileSource src ws objects one
  let ⟨roles⟩ ← allFacts (fun r => objectRoleSource src ws s objects r one) (s.worlds.flatMap (·.2))
  let ⟨old,seen⟩ ← marked (MappedPathSet.initialObjectsAt src s)
  return ⟨old,seen,fun t view linked worlds =>
    (initialObjectsAt_eq src ws s t view linked worlds metadata raw read files
      (fun world hw role hr => roles role (List.mem_flatMap.mpr ⟨world,hw,hr⟩))).trans seen⟩
