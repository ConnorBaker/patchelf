import ObjectOriginal
open Patchelf Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace NonemptyObjects
private def demand (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def allOf (xs : List α) (P : α → Prop) (acquire : (x : α) → Except String (PLift (P x))) :
    Except String (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::rest =>
    let ⟨head⟩ ← acquire x
    let ⟨tail⟩ ← allOf rest P acquire
    return ⟨by intro a member; rcases List.mem_cons.mp member with rfl|h; exact head; exact tail a h⟩

private def metadataAt (src : ByteArray) (ws : Words) (s : PathNameSource) : Except String (PLift (Metadata src ws s)) := do
  let v := s.view
  let ⟨hdr⟩ ← demand (∀ i ∈ List.range v.sections.size,
    rowResource src ws v.format.sectionTable (v.shBase i)) "changed object section-header field"
  let ⟨rows⟩ ← demand (v.sections.zipIdx.toList.all (fun (tab,_) =>
    !(tab.kind == 2 || tab.kind == 11) || (List.range (tab.file.len/v.format.symbol.size)).all
      (fun j => decide (rowResource src ws v.format.symbol (tab.file.pos+j*v.format.symbol.size))))=true)
    "changed declared symbol table"
  return ⟨⟨fun i h => hdr i (List.mem_range.mpr (by simpa using h)),by
    intro tab i member kind j hj
    have h := List.all_eq_true.mp rows (tab,i) (Array.mem_toList_iff.mpr member)
    rcases kind with k|k <;> simp [k] at h <;> exact h j hj⟩⟩

private def fileRights (src : ByteArray) (ws : Words) (os : List ObjectLocation) : Except String (PLift (Files src ws os)) := do
  let ⟨h⟩ ← demand (∀ a ∈ os.filterMap ObjectLocation.file, physical src ws a) "changed declared object file bytes"
  return ⟨fun o ho a found => h a (List.mem_filterMap.mpr ⟨o,ho,found⟩)⟩

private def memoryRights (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (os : List ObjectLocation) :
    Except String (PLift (Memory src ws v ls os)) :=
  allOf os _ (fun o => demand (∀ a ∈ (pieces ls o.memory).filterMap (cell src.size ls), physical src ws a)
    "changed initially mapped object bytes")

private def roleAt (src : ByteArray) (ws : Words) (s : PathNameSource) (os : List ObjectLocation) (r : PathNameRole) :
    Except String (PLift (Role src ws s os r)) := do
  let ⟨declared⟩ ← memoryRights src ws s.view r.layers os
  let ⟨actual,old⟩ ← marked (runtimeObjects src s r)
  let ⟨file⟩ ← fileRights src ws actual
  let ⟨memory⟩ ← memoryRights src ws s.view r.layers actual
  let coord := dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols"
  let len := (r.symbols.foldl (fun n ns => max n ns.size) 0)*s.view.format.symbol.size
  let ⟨symbols⟩ ← (show Except String (PLift (∀ a, coord=.ok a → VirtualFrame src ws s.view r.layers a len)) from do
    match h : coord with
    | .error _ => return ⟨by intro a e;contradiction⟩
    | .ok a =>
      let ⟨span,orig⟩ ← marked (s.view.runtimeOrigin (some r.layers) src a len)
      let ⟨kept⟩ ← demand (physical src ws span) "changed runtime symbol table"
      return ⟨by intro b hb; cases hb; exact ⟨span,orig,kept⟩⟩)
  return ⟨⟨declared,symbols,fun x h => by rw [old] at h;cases h;exact ⟨file,memory⟩⟩⟩

def fromOriginal (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String {old // initialObjectsAt src s=.ok old ∧
      ∀ t : PathNameSource, t.view=s.view → t.linked.map (·.extent)=s.linked.map (·.extent) →
        objectWorldKeys t=objectWorldKeys s → initialObjectsAt (emit src ws) t=.ok old} := do
  let ⟨metadata⟩ ← metadataAt src ws s
  let ⟨os,h⟩ ← marked (pathObjects src s)
  let ⟨fs⟩ ← fileRights src ws os
  let ⟨roles⟩ ← allOf s.worlds _ (fun w => allOf w.2 _ (roleAt src ws s os))
  let ⟨old,read⟩ ← marked (initialObjectsAt src s)
  return ⟨old,read,fun t v l k => (initialEq s t v l k metadata os h fs roles).trans read⟩
end NonemptyObjects
#print axioms NonemptyObjects.fromOriginal
