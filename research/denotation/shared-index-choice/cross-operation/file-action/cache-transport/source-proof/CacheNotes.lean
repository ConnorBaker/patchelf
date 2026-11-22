import CacheFrame
open Patchelf Elf CLI ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
namespace CacheFile
private theorem scanEq (xs : List RuntimeNoteArea) (v : View) (a b : Span → ByteArray)
    (same : ∀ x ∈ xs, a x.area=b x.area) (initial : Seen) :
    scan xs (scanObserved v a) initial = scan xs (scanObserved v b) initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan,List.forIn_cons]
    have ev : scanObserved v a x=scanObserved v b x := by simp only [scanObserved,same x List.mem_cons_self]
    rw [ev]
    congr 1
    funext result
    cases result with
    | done => rfl
    | yield acc => exact ih (fun y mem => same y (List.mem_cons_of_mem _ mem)) acc

def noteFrame (a : Ready src e) (q : Stage (emit src a.x.val) ids o r) :
    Except String (PLift ((NoteFrame.common (kept a.after)).check (emit (emit src a.x.val) q.ws)=.ok ())) := do
  let mid := emit src a.x.val
  let v := a.v
  let ⟨f,ident⟩ ← marked (identify mid)
  let ⟨rights⟩ ← needP (Licensed mid q.ws (DormantFrame.footprint mid f)) "replacement crosses erased header or table"
  let ⟨areas,read⟩ ← marked (runtimeNoteAreas v mid.size (fun i => v.format.field mid v.format.program (v.phBase i)))
  let ⟨projected,slots⟩ ← marked (runtimeNoteAreas v mid.size (fun i => field mid q.ws v.format v.format.program (v.phBase i)))
  let ⟨coordinates⟩ ← needP (projected=areas) "replacement moves elected note windows"
  let ⟨held⟩ ← needP (∀ x ∈ areas, Licensed mid q.ws [x.area]) "replacement changes retained note bytes"
  have base : Licensed mid q.ws [] := ⟨q.validWords.1,by simp⟩
  have vf := (DormantFrame.view_emit_footprint mid q.ws f ident rights).trans a.realize.2.1
  have tab := (view_eq (ws:=q.ws) (by simpa [mid] using a.enough) base).symm.trans vf
  have keys : observe v areas (window mid q.ws) = observe v areas (fun s => s.bytes mid) := by
    rw [observe_scan,observe_scan,scanEq areas v (window mid q.ws) (fun s => s.bytes mid) (fun y hy =>
      (window_eq base y.area).symm.trans (emit_read (held y hy) List.mem_cons_self))]
  have first : observe v areas (fun s => s.bytes mid)=.ok a.after := by
    have h := a.realize.2.2.2
    rw [observed] at h
    change (do let xs ← runtimeNoteAreas v mid.size (fun i => v.format.field mid v.format.program (v.phBase i)); observe v xs (fun s => s.bytes mid))=_ at h
    simpa only [read,Bind.bind,Except.bind] using h
  have plan : notes mid q.ws = .ok a.after := by
    change table mid q.ws = .ok v at tab
    simp only [notes,tab,Bind.bind,Except.bind,slots,coordinates,keys,first]
  have retained := (ResolutionCache.Projection.retained (src:=mid) (ws:=q.ws) (by simpa [mid] using a.enough) base)
  return ⟨by
    simp only [plan,Except.map] at retained
    change (NoteFrame.common (kept a.after)).check (emit mid q.ws) = _
    simp [NoteFrame.check,checkRetainedNotes,retained,Bind.bind,Except.bind,pure,Except.pure]⟩
end CacheFile
