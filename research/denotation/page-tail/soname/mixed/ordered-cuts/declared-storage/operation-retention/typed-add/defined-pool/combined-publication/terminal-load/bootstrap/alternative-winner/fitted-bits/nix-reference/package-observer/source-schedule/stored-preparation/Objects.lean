import Versions
import ObjectSupport
open Patchelf Elf ClassView StoredNeeded MappedPathSet
open VersionSupport
namespace StoredPreflight

abbrev rowResource (src : ByteArray) (ws : Words) (schema : Schema) (base : Nat) :=
  Licensed src ws (DormantFrame.slots.map (schema.locate · base))

private theorem fieldEq (f : Format) (live : rowResource src ws schema base) :
    f.field (emit src ws) schema base = f.field src schema base := by
  funext k
  have mem : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
  exact DormantFrame.read_licensed src ws _ live _ (List.mem_map.mpr ⟨k,mem,rfl⟩) _

structure OriginalObjects (src : ByteArray) (ws : Words) (s : PathNameSource) : Prop where
  headers : ∀ i, s.view.sections[i]?.isSome = true → rowResource src ws s.view.format.sectionTable (s.view.shBase i)
  symbols : ∀ tab i, (tab,i) ∈ s.view.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
    ∀ j < tab.file.len/s.view.format.symbol.size, rowResource src ws s.view.format.symbol (tab.file.pos+j*s.view.format.symbol.size)
  declared : pathObjects src s = .ok []
  roles : ∀ w ∈ s.worlds, ∀ r ∈ w.2, runtimeObjects src s r = .ok [] ∧
    ∀ addr, dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols" = .ok addr →
      VirtualFrame src ws s.view r.layers addr ((r.symbols.foldl (fun n names => max n names.size) 0)*s.view.format.symbol.size)
def objectWorldKeys (s : PathNameSource) := s.worlds.map fun (page,rs) => (page,rs.map objectKey)

theorem objectWorldExtents (s t : PathNameSource) (h : objectWorldKeys t = objectWorldKeys s) :
    t.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) =
      s.worlds.map (fun (page,rs) => (page,rs.map PathNameRole.extent)) := by
  have eq := congrArg (List.map (fun (p : Nat × List ObjectKey) => (p.1,p.2.map (·.1)))) h
  simpa [objectWorldKeys,List.map_map,Function.comp_def,objectKey] using eq

theorem objectLocations (s t : PathNameSource) (view : t.view = s.view)
    (links : t.linked.map (·.extent) = s.linked.map (·.extent)) (worlds : objectWorldKeys t = objectWorldKeys s)
    (resources : OriginalObjects src ws s) :
    pathObjects (emit src ws) t = .ok [] ∧ structuredObjects (emit src ws) t = structuredObjects src s := by
  have extents := objectWorldExtents s t worlds
  have skip (tab : ClassView.Section) (i : Nat) (hp : (tab,i) ∈ s.view.sections.zipIdx)
      (kind : tab.kind = 2 ∨ tab.kind = 11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      structuredObject (emit src ws) t i j = structuredObject src s i j := by
    apply structuredObject_eq src (emit src ws) s t view links extents i j
    intro selected found
    obtain ⟨bound,entry⟩ := Array.mem_zipIdx' hp
    rw [Array.getElem?_eq_getElem bound] at found
    have eq := (Option.some.inj found).symm.trans entry.symm
    subst selected
    exact fieldEq _ (resources.symbols tab i hp kind j hj)
  have h := objectLocations_eq true s.view src (emit src ws) (emit_size ..) (256^s.view.format.word) false
    (structuredObject (emit src ws) t) (structuredObject src s)
    (fun i hi => fieldEq _ (resources.headers i hi)) (fun t i ht hk j hj => fieldEq _ (resources.symbols t i ht hk j hj)) skip
  refine ⟨?_,structuredObjects_eq src (emit src ws) s t view skip⟩
  simpa only [pathObjects,view,h] using resources.declared

private theorem emptyValues (data : ByteArray) (s : PathNameSource)
    (objects : pathObjects data s = .ok [])
    (actual : ∀ w ∈ s.worlds, ∀ r ∈ w.2, runtimeObjects data s r = .ok []) :
    initialObjectsAt data s = .ok ((structuredObjects data s).map (fun (i,j) => (i,j,none)),emptyWorlds s (([],[]) : List ObjectValue × List ObjectValue)) := by
  have worlds : s.worlds.mapM (fun (page,rs) => do
      let result ← rs.mapM fun (r : PathNameRole) => do
        let a ← objectValues s.view data r.layers [] page
        let b ← runtimeObjectValues data s r page
        pure (a,b)
      pure (page,result)) = .ok (emptyWorlds s (([],[]) : List ObjectValue × List ObjectValue)) := by
    apply listEntries
    rintro ⟨page,rs⟩ w
    have roles : rs.mapM (fun r => do
        let a ← objectValues s.view data r.layers [] page
        let b ← runtimeObjectValues data s r page
        pure (a,b)) = .ok (rs.map fun _ => (([],[]) : List ObjectValue × List ObjectValue)) := by
      apply listEntries
      intro r hr
      simp [runtimeObjectValues,actual _ w _ hr,objectValues,bind,pure,Except.bind,Except.pure]
    exact congrArg (fun x : Except String _ => do return (page, ← x)) roles
  simp only [initialObjectsAt,objects,bind,Except.bind] at *
  rw [worlds]
  rfl

theorem noObjects (s t : PathNameSource) (view : t.view = s.view)
    (links : t.linked.map (·.extent) = s.linked.map (·.extent)) (worlds : objectWorldKeys t = objectWorldKeys s)
    (resources : OriginalObjects src ws s) :
    ∃ v, initialObjectsAt src s = .ok v ∧ initialObjectsAt (emit src ws) t = .ok v := by
  obtain ⟨locations,structured⟩ := objectLocations s t view links worlds resources
  have fresh : ∀ w ∈ t.worlds, ∀ r ∈ w.2, runtimeObjects (emit src ws) t r = .ok [] := by
    intro w hw r hr
    have mw : (w.1,w.2.map objectKey) ∈ objectWorldKeys s := worlds ▸ List.mem_map_of_mem hw
    obtain ⟨z,hz,key⟩ := List.mem_map.mp mw
    have rk : z.2.map objectKey = w.2.map objectKey := congrArg Prod.snd key
    have mem : objectKey r ∈ z.2.map objectKey := rk ▸ List.mem_map_of_mem hr
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    obtain ⟨old,licensed⟩ := resources.roles z hz q hq
    exact (runtimeObjects_eq src ws s t q r view eq.symm licensed).trans old
  have first := emptyValues src s resources.declared (fun w hw r hr => (resources.roles w hw r hr).1)
  have second := emptyValues (emit src ws) t locations fresh
  have eq := congrArg (List.map (fun (k : Nat × List ObjectKey) => (k.1,k.2.length))) worlds
  have shape : worldShape t = worldShape s := by simpa [worldShape,objectWorldKeys,List.map_map,Function.comp_def] using eq
  have identical := worldEq (([],[]) : List ObjectValue × List ObjectValue) s t shape
  rw [structured,identical] at second
  exact ⟨_,first,second⟩
end StoredPreflight
