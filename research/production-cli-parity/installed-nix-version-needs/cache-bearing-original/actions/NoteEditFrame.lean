import PhysicalOwners
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded Projection
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem observed_congr (v : View) (areas : List RuntimeNoteArea) (a b : Span → ByteArray)
    (agree : ∀ r ∈ areas, a r.area = b r.area) :
    observe v areas a = observe v areas b := by
  rw [observe_scan, observe_scan]
  have aux (xs : List RuntimeNoteArea) (seen : Seen)
      (eq : ∀ r ∈ xs, a r.area = b r.area) :
      scan xs (scanObserved v a) seen = scan xs (scanObserved v b) seen := by
    induction xs generalizing seen with
    | nil => rfl
    | cons x xs ih =>
      have top : scanObserved v a x = scanObserved v b x := by simp [scanObserved,eq x (by simp)]
      simp only [scan,List.forIn_cons,top]
      congr 1
      funext s
      cases s with
      | done => rfl
      | yield next => exact ih _ (fun r h => eq r (by simp [h]))
  rw [aux areas _ agree]

structure NoteEdit (src : ByteArray) (ws : Words) (v : View) where
  valid : Licensed src ws []
  size : 64 ≤ src.size
  sameView : table src ws = .ok v
  areas : List RuntimeNoteArea
  source : runtimeNoteAreas v src.size (fun i => v.format.field src v.format.program (v.phBase i)) = .ok areas
  geometry : runtimeNoteAreas v src.size (fun i => field src ws v.format v.format.program (v.phBase i)) = .ok areas
  reads : ∀ a ∈ areas, Licensed src ws [a.area]

attribute [local irreducible] observe table runtimeNoteAreas window ClassView.view in
theorem NoteEdit.values (s : NoteEdit src ws v) :
    view (emit src ws) = .ok v ∧ v.noteMeanings (emit src ws) = v.noteMeanings src ∧
    v.runtimeCacheNotes (emit src ws) = v.runtimeCacheNotes src := by
  have opened := (view_eq s.size s.valid).trans s.sameView
  have frames (a : RuntimeNoteArea) (member : a ∈ s.areas) : window src ws a.area = a.area.bytes src :=
    (window_eq s.valid _).symm.trans (emit_read (s.reads a member) (by simp))
  have groups := notes_eq s.size s.valid
  simp only [notes,s.sameView,s.geometry,opened,bind,Except.bind] at groups
  refine ⟨opened,groups.trans ?_,?_⟩
  · simp only [observed,s.source,bind,Except.bind]
    exact observed_congr v s.areas (window src ws) (fun area => area.bytes src) frames
  · rw [runtime_eq s.valid]
    simp only [runtime,View.runtimeCacheNotes,View.notesWith,RuntimeNoteArea.readAll,s.source,s.geometry,bind,Except.bind]
    congr 1
    have eq (xs : List RuntimeNoteArea) (all : ∀ a ∈ xs, window src ws a.area = a.area.bytes src) :
        xs.mapM (fun a => cacheNotesIn v.format a (window src ws a.area)) =
        xs.mapM (fun a => cacheNotesIn v.format a (a.area.bytes src)) := by
      induction xs with
      | nil => rfl
      | cons a xs ih => rw [List.mapM_cons,List.mapM_cons,all a (by simp),ih (fun r h => all r (by simp [h]))]
    exact eq s.areas frames
end Patchelf.Elf.ResolutionCache.Phases
