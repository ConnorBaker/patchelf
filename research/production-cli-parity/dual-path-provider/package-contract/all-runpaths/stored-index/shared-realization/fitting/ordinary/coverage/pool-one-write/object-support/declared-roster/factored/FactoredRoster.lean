import JoinedObjects
import SourceRoleView
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
namespace SingleSource.Factored

private local instance : DecidableEq ObjectLocation := by
  intro x y
  cases x; cases y
  simp only [ObjectLocation.mk.injEq]
  infer_instance

abbrev fields (v : View) := v.format.field
private def noMarkers (v : View) (read : Schema → Nat → Slot → Nat) :=
  ∀ i : Fin v.sections.size, v.sections[i].kind = 2 ∨ v.sections[i].kind = 11 →
    ∀ j : Fin (v.sections[i].file.len/v.format.symbol.size),
      let word := read v.format.symbol (v.sections[i].file.pos+j*v.format.symbol.size)
      (word .info % 16 != 1 || word .info / 16 != 0 || word .flags % 4 != 2)=true

private instance (v : View) (read : Schema → Nat → Slot → Nat) : Decidable (noMarkers v read) := by unfold noMarkers; infer_instance

private theorem erased (s : PathNameSource)
    (frame : noMarkers s.view (fields s.view src)) :
    pathObjects src s = (do return (← objectLocationsUsing true s.view src.size (fields s.view src)
      (256^s.view.format.word) false).filter (·.file.isSome)) ∧ structuredObjects src s=[] := by
  have absent (tab : ClassView.Section) (i : Nat) (mem : (tab,i) ∈ s.view.sections.zipIdx)
      (ht : tab.kind=2 ∨ tab.kind=11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      structuredObject src s i j=false := by
    have ⟨hi,tabAt⟩ := Array.mem_zipIdx' mem
    have seen : s.view.sections[i]?=some tab := by simp [hi,tabAt]
    have no := frame ⟨i,hi⟩ (tabAt ▸ ht) ⟨j,tabAt ▸ hj⟩
    unfold structuredObject
    simp only [seen,Id.run]
    dsimp only at no
    change (if _ then _ else _) = _
    rw [if_pos (by simpa only [tabAt] using no)]
    rfl
  have same : objectLocationsAt true s.view src (256^s.view.format.word) false (structuredObject src s) =
      objectLocationsUsing true s.view src.size (fields s.view src) (256^s.view.format.word) false := by
    simp only [objectLocationsAt,objectLocationsUsing,fields]
    congr 1
    apply Array.forIn'_congr rfl rfl
    intro ⟨tab,i⟩ mem acc
    dsimp only
    split
    next => rfl
    next h =>
      have ht : tab.kind=2 ∨ tab.kind=11 := by
        by_cases k : tab.kind=2
        · exact .inl k
        · exact .inr (by simpa [k] using h)
      congr 1
      funext u
      congr 1
      funext u
      congr 1
      simp only [objectRowsUsing,Std.Legacy.Range.forIn_eq_forIn_range']
      congr 1
      apply List.forIn'_congr rfl rfl
      intro j hj acc
      simp only [absent tab i mem ht j (by simpa using hj)]
  refine ⟨by simp only [pathObjects,same],?_⟩
  have sameMarks : objectMarkers s.view (structuredObject src s) =
      objectMarkers s.view (fun _ _ => false) := by
    unfold objectMarkers
    congr 1
    apply Array.forIn'_congr rfl rfl
    intro ⟨tab,i⟩ mem acc
    dsimp only
    split
    next ht =>
      congr 1
      simp only [Std.Legacy.Range.forIn_eq_forIn_range']
      apply List.forIn'_congr rfl rfl
      intro j hj a
      dsimp only
      rw [absent tab i mem (by simpa using ht) j (by simpa using hj)]
    next => rfl
  rw [structuredObjects,sameMarks]
  have noop {α β : Type} (xs : List α) (b : β) : xs.foldl (fun x _ => x) b = b := by
    induction xs with | nil => rfl | cons x rest ih => exact ih
  simp [objectMarkers,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    noop,Array.forIn_pure_yield_eq_foldl]
  simpa only [Array.foldl_toList,Array.size_zipIdx] using noop s.view.sections.zipIdx.toList ([] : List (Nat×Nat))

def certified (q : Project src raw force) :
    let m := q.p.model src q.s.view.format
    Except String (PLift (∀ t : PathNameSource, t.view = m.v →
      pathObjects (image q.p src) t = pathObjects src q.s ∧
      structuredObjects (image q.p src) t = structuredObjects src q.s)) := do
  let m := q.p.model src q.s.view.format
  let v := m.v
  let read := fun schema base slot => (sparseInput src q.p.words).scalar v.format (Schema.locate schema slot base)
  let row := objectLocationsUsing true v src.size read (256^v.format.word) false
  let ⟨rawRows,h⟩ ← getRead row
  let ⟨original,source⟩ ← getRead (pathObjects src q.s)
  let ⟨same⟩ ← demand (rawRows.filter (·.file.isSome) = original ∧ structuredObjects src q.s = [])
    "projected symbol geometry changed"
  let ⟨absent⟩ ← demand (noMarkers v read) "structured object needs DYNAMIC extent coverage"
  have actual : read=fields v (image q.p src) := by
    funext schema base slot
    simp only [read,sparse_eq,actualInput,fields,Format.field,image]
  have no : noMarkers v (fields v (image q.p src)) := actual ▸ absent
  have wire : objectLocationsUsing true v (image q.p src).size (fields v (image q.p src)) (256^v.format.word) false
      = .ok rawRows := by
    rw [←actual,show (image q.p src).size=src.size from emit_size ..]
    exact h
  return ⟨by
    intro t hv
    have rights : noMarkers t.view (fields t.view (image q.p src)) := hv.symm ▸ no
    have ⟨places,markers⟩ := erased t rights
    rw [hv,wire] at places
    exact ⟨places.trans (by simp [source,same.1,bind,Except.bind,pure,Except.pure]),
      markers.trans same.2.symm⟩⟩

def declaredRosters (q : Project src raw force) : Except String (PLift (
    ∀ t : PathNameSource, pathNameSource (image q.p src) = .ok (some t) →
      pathObjects (image q.p src) t = pathObjects src q.s ∧
      structuredObjects (image q.p src) t = structuredObjects src q.s)) := do
  let ⟨cert⟩ ← certified q
  have parsed : view (image q.p src) = .ok (q.p.model src q.s.view.format).v := by
    simpa only [model_out] using (q.p.model src q.s.view.format).parsed q.frame
  return ⟨fun t h => cert t (Except.ok.inj ((electedView h).symm.trans parsed))⟩

def fromOriginalDeclared (src raw : ByteArray) (force : Bool) :
    Except String {q : Project src raw force // ObjectAgreement q ∧
      ∀ t : PathNameSource, pathNameSource (image q.p src) = .ok (some t) →
        pathObjects (image q.p src) t = pathObjects src q.s ∧
        structuredObjects (image q.p src) t = structuredObjects src q.s} := do
  let ⟨q,o⟩ ← fromOriginalObjects src raw force
  return ⟨q,o,(← declaredRosters q).down⟩

end SingleSource.Factored
