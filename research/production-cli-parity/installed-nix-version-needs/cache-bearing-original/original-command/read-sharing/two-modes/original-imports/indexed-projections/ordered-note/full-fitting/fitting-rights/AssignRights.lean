import LoopRights
import ModeAssignments
open Patchelf.Elf ClassView StoredNeeded CacheFitImage
namespace FitRights
deriving instance ReflBEq, LawfulBEq for Span
private theorem tags_keep (run : inputTags v getTag tabs xs = .ok (fs,ys)) (old : r ∈ xs) : r ∈ ys := by
  unfold inputTags at run
  obtain ⟨out,h,ret⟩ := stepOk run
  cases ret
  apply keep _ _ _ (fun acc => r ∈ acc.snd) _ old h
  intro t ht a z hit
  dsimp only at hit
  split at hit
  · obtain ⟨_,_,hit⟩ := stepOk hit
    cases hit; exact ⟨_,rfl,List.mem_append_right _⟩
  · contradiction

private theorem reloc_keep (run : relocationReads origin records s xs = .ok ys) (old : r ∈ xs) : r ∈ ys := by
  unfold relocationReads at run
  obtain ⟨out,h,ret⟩ := stepOk run
  cases ret
  apply keep _ _ _ (fun l => r ∈ l) _ old h
  intro world hw a z hit
  obtain ⟨rs,hr,ret⟩ := stepOk hit
  cases ret; refine ⟨_,rfl,fun old => ?_⟩
  apply keep _ _ _ (fun l => r ∈ l) _ old hr
  intro role hm a z hit
  obtain ⟨seen,_,rest⟩ := stepOk hit
  obtain ⟨rs,walk,ret⟩ := stepOk rest
  cases ret; refine ⟨_,rfl,fun old => ?_⟩
  rw [← Array.forIn_toList] at walk
  apply keep _ _ _ (fun l => r ∈ l) _ old walk
  intro item hm a z hit
  obtain ⟨addr,len,sites⟩ := item
  dsimp only at hit
  split at hit
  · obtain ⟨_,_,ret⟩ := stepOk hit
    cases ret; exact ⟨_,rfl,fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)⟩
  · cases hit; exact ⟨_,rfl,List.mem_append_right _⟩

private theorem recoverRead {src : ByteArray} {ws : Words} {reads : List Span}
    (lic : Licensed src ws reads) (bound : r.pos+r.len ≤ src.size)
    (member : ∀ w ∈ ws, w.1.overlaps r = true → r ∈ reads) : Licensed src ws [r] := by
  refine ⟨lic.1,?_⟩
  intro t ht
  have eq : t = r := by simpa using ht
  subst t
  refine ⟨bound,fun w hw j lo hi => ?_⟩
  have length := (lic.1 w hw).2.1
  have idx := j.isLt
  have overlap : w.1.overlaps r = true := by simp [Span.overlaps]; omega
  exact (lic.2 r (member w hw overlap)).2 w hw j lo hi

theorem assigned (hit : OriginalComparison.versionModeAssignments src s area span patch tabs frames tag = .ok (ws,rs))
    (lic : Licensed src ws rs) (member : r ∈ frames) (bound : r.pos+r.len ≤ src.size) :
    Licensed src ws [r] := by
  rw [assignBase] at hit
  unfold assignFrom at hit
  obtain ⟨_,_,hit⟩ := stepOk hit
  obtain ⟨⟨fields,reads⟩,ht,hit⟩ := stepOk hit
  obtain ⟨objects,_,hit⟩ := stepOk hit
  obtain ⟨saved,hr,hit⟩ := stepOk hit
  cases hit
  apply recoverRead lic bound
  intro w hw ov
  have seen := reloc_keep hr (List.mem_append_right objects (tags_keep ht (List.mem_append_right _ member)))
  have used : (span::fields).any (·.overlaps r) = true := by
    rcases List.mem_cons.mp hw with eq | tail
    · subst w; simp [ov]
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tail
      exact List.any_eq_true.mpr ⟨c,List.mem_cons_of_mem _ hc,ov⟩
  exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨seen,used⟩)
end FitRights
