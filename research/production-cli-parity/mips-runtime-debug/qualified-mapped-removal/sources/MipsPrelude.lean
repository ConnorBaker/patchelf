import NoteMemoryView
import Patchelf.Elf.MipsRuntime
namespace Patchelf.Elf.ClassView.MipsPrelude
open StoredNeeded
abbrev Worlds := List (Nat × List LoadPages × List Nat)
def fields (v : View) (src : ByteArray) (origin i : Nat) :=
  v.format.field src v.format.program (origin+i*v.format.program.size)
def phtReads (v : View) (origin : Nat) :=
  (List.range v.segments.size).flatMap fun i =>
    DormantFrame.slots.map (v.format.program.locate · (origin+i*v.format.program.size))
def support (src : ByteArray) (v : View) (worlds : Worlds) :=
  DormantFrame.footprint src v.format ++ phtReads v v.pht.pos ++
    (worlds.flatMap (fun w => w.2.2)).eraseDups.flatMap (phtReads v)
theorem fields_frame (h : Licensed src ws (phtReads v origin)) (hi : i < v.segments.size) :
    fields v (emit src ws) origin i = fields v src origin i := by
  funext k
  have hk : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
  exact DormantFrame.read_licensed src ws _ h _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨k,hk,rfl⟩⟩) v.format
private theorem project {xs : List α} {f g : α → Option β} (same : ∀ i ∈ xs, f i = g i) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons,same x (by simp),ih (fun i hi => same i (by simp [hi]))]
theorem extents_frame (h : Licensed src ws (phtReads v origin)) :
    v.dynamicExtents (emit src ws) origin = v.dynamicExtents src origin := by
  unfold View.dynamicExtents
  apply Array.toList_inj.mp
  simp only [Array.toList_filterMap,Array.toList_range]
  apply project
  intro i hi
  have eq := fields_frame h (List.mem_range.mp hi)
  unfold fields at eq
  rw [eq]

theorem election (v : View) (old : view src = .ok v) (ident : identify src = .ok v.format)
    (worlds : Worlds) (h : Licensed src ws (support src v worlds)) :
    let p := fields v src v.pht.pos
    let q := fields v (emit src ws) v.pht.pos
    view (emit src ws) = .ok v ∧
      phtWorlds v q .both = phtWorlds v p .both ∧
      (List.range v.segments.size).map q = (List.range v.segments.size).map p ∧
      ∀ w ∈ worlds, ∀ origin ∈ w.2.2, v.dynamicExtents (emit src ws) origin = v.dynamicExtents src origin := by
  dsimp only
  have narrow (l : List Span) (subset : ∀ s ∈ l, s ∈ support src v worlds) : Licensed src ws l :=
    ⟨h.1,fun s hs => h.2 s (subset s hs)⟩
  have hv := DormantFrame.view_emit_footprint src ws v.format ident
    (narrow _ (fun s hs => by simp [support,hs]))
  have hp := narrow (phtReads v v.pht.pos) (fun s hs => by simp [support,hs])
  have rows := List.map_congr_left (l := List.range v.segments.size) (fun i hi => fields_frame hp (List.mem_range.mp hi))
  refine ⟨hv.trans old,?_,rows,?_⟩
  · simp only [phtWorlds,rows]
  · intro w hw origin ho
    apply extents_frame
    apply narrow
    intro s hs
    simp only [support,List.mem_append]
    right
    apply List.mem_flatMap.mpr
    exact ⟨origin,by simpa using (List.mem_flatMap.mpr ⟨w,hw,ho⟩ : origin ∈ worlds.flatMap (fun w => w.2.2)),hs⟩
end Patchelf.Elf.ClassView.MipsPrelude
