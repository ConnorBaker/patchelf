import NoteGroups
import NoteRename
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView Projection StoredNeeded
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def survivingRows (g : Geometry) :=
  ((List.range g.indices.size).filter fun i => (g.indices[i]?.join).isSome).toArray

def retainedFromOriginal (g : Geometry) (before : Groups) := (survivingRows g).map fun i => before[i]!
abbrev Route := RuntimeNoteArea × Nat
def moveArea (pair : Route) := reindex pair.1 pair.2
def routes (areas : List RuntimeNoteArea) (g : Geometry) : List Route :=
  areas.filterMap fun a => (g.indices[a.segment]?.join).map (a,·)

structure Placement (src : ByteArray) (ws : Words) (old model : View)
    (g : Geometry) (rt : Option RuntimeCacheNote) (before : Groups) where
  oldAreas : List RuntimeNoteArea
  originalAreas : runtimeNoteAreas old src.size (fun i => old.format.field src old.format.program (old.phBase i)) = .ok oldAreas
  packed : runtimeNoteAreas model src.size (fun i => field src ws model.format model.format.program (model.phBase i)) =
    .ok ((routes oldAreas g).map moveArea)
  format : model.format=old.format
  extent : (survivingRows g).size = g.phdrs.size
  segments : model.segments.size=(survivingRows g).size
  ranks : ∀ entry ∈ before.toList.zipIdx, (rt.any (·.segment == entry.2)) = false →
    ∃ o, g.indices[entry.2]?=some o ∧
      match o with
      | none => entry.1=[]
      | some j => (survivingRows g)[j]?=some entry.2
  clearSource : ∀ i ∈ survivingRows g, (before[i]!.any (fun (kind,name,_) => kind==nixCacheNoteType.toNat && name==nixCacheOwner))=false
  cover : ∀ j (hj : j < (survivingRows g).size), before[(survivingRows g)[j]]! ≠ [] →
    ∃ pair ∈ routes oldAreas g, pair.2=j
  original : ∀ pair ∈ routes oldAreas g,
    (survivingRows g)[pair.2]?=some pair.1.segment ∧
    pair.1.meanings old.format src = .ok before[pair.1.segment]! ∧
    cacheNotesIn old.format pair.1 (pair.1.area.bytes src) = .ok [] ∧ Licensed src ws [pair.1.area]

theorem Placement.groups (p : Placement src ws old v g rt before) (valid : Licensed src ws [])
    (viewModel : table src ws = .ok v) : notes src ws = .ok (retainedFromOriginal g before) := by
  simp only [notes,viewModel,p.packed,bind,Except.bind,observe_scan]
  apply scan_from_source
  · simp [retainedFromOriginal,p.segments]
  · intro i
    left
    simp [Array.getElem?_replicate]
    split <;> rfl
  · intro i hi nonempty
    obtain ⟨pair,mem,ordinal⟩ := p.cover i (by simpa [retainedFromOriginal] using hi) (by simpa [retainedFromOriginal] using nonempty)
    exact Or.inr ⟨moveArea pair,List.mem_map.mpr ⟨pair,mem,rfl⟩,ordinal⟩
  · intro a ha
    obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨rank,meaning,_,license⟩ := p.original pair hp
    refine ⟨before[pair.1.segment]!,?_,?_⟩
    · simp [retainedFromOriginal,moveArea,reindex,Array.getElem?_map,rank]
    · have bytes := (window_eq valid pair.1.area).symm.trans (emit_read license (by simp))
      simpa only [scanObserved,moveArea,reindex,p.format,bytes,RuntimeNoteArea.meanings,recordsIn] using meaning

theorem Placement.align (p : Placement src ws old v g rt before) :
    aligned rt g.indices before (retainedFromOriginal g before) := by
  intro pair hp miss
  obtain ⟨o,ho,rank⟩ := p.ranks pair hp miss
  refine ⟨o,ho,?_⟩
  cases o with
  | none => simp [rank]
  | some j =>
    have pos : before[pair.2]?=some pair.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hp
    obtain ⟨h,eq⟩ := getElem?_eq_some_iff.mp pos
    simp [retainedFromOriginal,Array.getElem?_map,rank,getElem!_pos before pair.2 h,eq]

theorem Placement.clear (p : Placement src ws old v g rt before) :
    (retainedFromOriginal g before).any (fun rows => rows.any fun (kind,name,_) =>
      kind==nixCacheNoteType.toNat && name==nixCacheOwner) = false := by
  apply Array.any_eq_false.mpr
  intro i h
  have hi : i<(survivingRows g).size := by simpa [retainedFromOriginal] using h
  have ok := p.clearSource (survivingRows g)[i] (Array.getElem_mem hi)
  simp [retainedFromOriginal,ok]

private theorem empty_reads (xs : List α) (f : α → Except String (List β))
    (h : ∀ a ∈ xs, f a = .ok []) : (do return (← xs.mapM f).flatten) = Except.ok [] := by
  have eq : xs.mapM f = .ok (xs.map (fun _ => ([] : List β))) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.mapM_cons,h a (by simp),ih fun b hb => h b (by simp [hb])]
      rfl
  rw [eq]
  simp [pure,Except.pure,bind,Except.bind]

theorem Placement.cache_absent (p : Placement src ws old v g rt before) (valid : Licensed src ws []) :
    runtime src ws v = .ok [] := by
  unfold runtime
  rw [p.packed]
  simp only [bind,Except.bind]
  apply empty_reads
  intro a member
  obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,_,old,lic⟩ := p.original _ hp
  have bytes := (window_eq valid pair.1.area).symm.trans (emit_read lic (by simp))
  change cacheNotesIn v.format (reindex pair.1 pair.2) (window src ws pair.1.area) = _
  rw [bytes,p.format]
  exact no_cache_preserved _ _ _ _ old

end Patchelf.Elf.ResolutionCache.Phases
