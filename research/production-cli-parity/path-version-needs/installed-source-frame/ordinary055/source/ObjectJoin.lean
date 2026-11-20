import ObjectSupport
import ObjectPayloadSupport
open Patchelf.Elf ClassView StoredNeeded
namespace VersionSupport
set_option maxHeartbeats 300000

theorem mapM_keys (xs ys : List α) (key : α → κ) (f g : α → Except String β)
    (keys : ys.map key = xs.map key)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, key y = key x → f y = g x) :
    ys.mapM f = xs.mapM g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at keys
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at keys
      simp only [List.mapM_cons,agree x (by simp) y (by simp) keys.1,
        ih ys keys.2 (fun a ha b hb eq => agree a (by simp [ha]) b (by simp [hb]) eq)]

def objectWorldKeys (s : PathNameSource) := s.worlds.map fun (page,rs) => (page,rs.map objectKey)

theorem objectWorldExtents (s t : PathNameSource) (h : objectWorldKeys t = objectWorldKeys s) :
    t.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) =
      s.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) := by
  have eq := congrArg (List.map (fun (p : Nat × List ObjectKey) => (p.1,p.2.map (·.1)))) h
  simpa [objectWorldKeys,List.map_map,Function.comp_def,objectKey] using eq

structure ObjectRoleFrame (src : ByteArray) (ws : Words) (s : PathNameSource)
    (objects : List ObjectLocation) (role : PathNameRole) : Prop where
  declaredMemory : ∀ obj ∈ objects, PayloadFrame src ws s.view role.layers obj.memory
  symbols : ∀ addr, dynamicValue role.rows 6 "ambiguous object symbols" "missing object symbols" = .ok addr →
    VirtualFrame src ws s.view role.layers addr
      ((role.symbols.foldl (fun n names => max n names.size) 0)*s.view.format.symbol.size)
  runtime : ∀ actual, MappedPathSet.runtimeObjects src s role = .ok actual →
    (∀ obj ∈ actual, ∀ area, obj.file = some area → physical src ws area) ∧
    (∀ obj ∈ actual, PayloadFrame src ws s.view role.layers obj.memory)

theorem objectRole_eq (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (objects : List ObjectLocation) (role fresh : PathNameRole)
    (view : t.view = s.view) (key : objectKey fresh = objectKey role)
    (files : ∀ obj ∈ objects, ∀ area, obj.file = some area → physical src ws area)
    (frame : ObjectRoleFrame src ws s objects role) :
    (do let declared ← objectValues t.view (emit src ws) fresh.layers objects
        let actual ← MappedPathSet.runtimeObjectValues (emit src ws) t fresh
        pure (declared,actual)) =
    (do let declared ← objectValues s.view src role.layers objects
        let actual ← MappedPathSet.runtimeObjectValues src s role
        pure (declared,actual)) := by
  have layers : fresh.layers = role.layers := congrArg (fun k => k.2.1) key
  have declared := objectValues_eq objects files frame.declaredMemory
  simp only [view,layers,declared,MappedPathSet.runtimeObjectValues,
    runtimeObjects_eq src ws s t role fresh view key frame.symbols]
  cases old : MappedPathSet.runtimeObjects src s role with
  | error => rfl
  | ok actual =>
    obtain ⟨files,memory⟩ := frame.runtime actual old
    simp only [bind,Except.bind]
    rw [objectValues_eq actual files memory]

theorem initialObjectsAt_eq (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (view : t.view = s.view)
    (linked : t.linked.map (·.extent) = s.linked.map (·.extent))
    (worlds : objectWorldKeys t = objectWorldKeys s)
    (metadata : ObjectMetaFrame src ws s.view)
    (raw : List ObjectLocation)
    (read : objectLocationsWith s.view src (256^s.view.format.word) false (MappedPathSet.structuredObject src s) = .ok raw)
    (files : ∀ obj ∈ raw.filter (·.file.isSome), ∀ area, obj.file = some area → physical src ws area)
    (roles : ∀ world ∈ s.worlds, ∀ role ∈ world.2,
      ObjectRoleFrame src ws s (raw.filter (·.file.isSome)) role) :
    MappedPathSet.initialObjectsAt (emit src ws) t = MappedPathSet.initialObjectsAt src s := by
  have extents := objectWorldExtents s t worlds
  have skip (tab : Section) (i : Nat) (hp : (tab,i) ∈ s.view.sections.zipIdx)
      (kind : tab.kind = 2 ∨ tab.kind = 11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      MappedPathSet.structuredObject (emit src ws) t i j = MappedPathSet.structuredObject src s i j := by
    apply structuredObject_eq src (emit src ws) s t view linked extents i j
    intro selected found
    obtain ⟨bound,entry⟩ := Array.mem_zipIdx' hp
    have eq : selected = tab := by
      rw [Array.getElem?_eq_getElem bound] at found
      exact (Option.some.inj found).symm.trans entry.symm
    subst selected
    exact metadata.symbolFields tab i hp kind j hj
  have locations := objectLocations_eq s.view src (emit src ws) (emit_size ..) (256^s.view.format.word) false
    (MappedPathSet.structuredObject (emit src ws) t) (MappedPathSet.structuredObject src s)
    metadata.fields metadata.symbolFields skip
  have structured := structuredObjects_eq src (emit src ws) s t view skip
  have linkedBytes : (raw.filter (·.file.isSome)).map (fun obj => (obj.table,obj.symbol,obj.file.map (·.bytes (emit src ws)))) =
      (raw.filter (·.file.isSome)).map (fun obj => (obj.table,obj.symbol,obj.file.map (·.bytes src))) := by
    apply List.map_congr_left
    intro obj member
    cases hf : obj.file with
    | none => rfl
    | some area => simp only [Option.map_some]; rw [emit_read (files obj member area hf) (by simp)]
  have worldReads : t.worlds.mapM (fun (page,rs) => do
      let values ← rs.mapM fun (role : PathNameRole) => do
        let declared ← objectValues t.view (emit src ws) role.layers (raw.filter (·.file.isSome))
        let actual ← MappedPathSet.runtimeObjectValues (emit src ws) t role
        pure (declared,actual)
      pure (page,values)) =
      s.worlds.mapM (fun (page,rs) => do
        let values ← rs.mapM fun (role : PathNameRole) => do
          let declared ← objectValues s.view src role.layers (raw.filter (·.file.isSome))
          let actual ← MappedPathSet.runtimeObjectValues src s role
          pure (declared,actual)
        pure (page,values)) := by
    apply mapM_keys s.worlds t.worlds (fun (p : Nat × List PathNameRole) => (p.1,p.2.map objectKey)) _ _ worlds
    intro a ha b hb same
    obtain ⟨pageEq,keys⟩ := Prod.mk.inj same
    have inner := mapM_keys a.2 b.2 objectKey _ _ keys (fun r hr q hq key =>
      objectRole_eq src ws s t _ r q view key files (roles a ha r hr))
    simp only [inner,pageEq]
  simp only [view,bind,Except.bind] at worldReads
  simp only [MappedPathSet.initialObjectsAt,view,locations,read,bind,Except.bind,emit_size,
    linkedBytes,structured,worldReads]

theorem initialObjects_eq (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (before : pathNameSource src = .ok (some s))
    (after : pathNameSource (emit src ws) = .ok (some t))
    (kept : MappedPathSet.initialObjectsAt (emit src ws) t = MappedPathSet.initialObjectsAt src s) :
    MappedPathSet.initialObjects (emit src ws) = MappedPathSet.initialObjects src := by
  simp only [MappedPathSet.initialObjects,before,after,bind,Except.bind,kept]
