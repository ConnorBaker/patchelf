module
public import Patchelf.Elf.ClassPlacement
import all Patchelf.Elf.StoredNeeded
@[expose] public section

namespace Patchelf.Elf.ClassView
theorem vacantPoolStart_iff (src payload : ByteArray) (origins : Array Nat) (first limit align : Nat) :
    (vacantPoolStart src payload origins first limit align).isSome ↔
    ∃ off, first ≤ off ∧ off < limit ∧ off+payload.size ≤ src.size ∧ off%align=0 ∧
      (src.extract off (off+payload.size)).data.all (· == 0)=true ∧
      (origins.all fun p => p < off || off+payload.size ≤ p || src[p]? == payload[p-off]?)=true := by
  unfold vacantPoolStart
  rw [← Std.Iter.find?_toList,Std.Rco.toList_iter,List.find?_isSome]
  simp only [Std.Rco.mem_toList_iff_mem,Std.Rco.mem_iff,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq]
  grind

/-- Extending a nonempty, equal-file/memory LOAD within its last mapped page
keeps every initial source and readability decision, including for shadowed
addresses. The byte stored at a file origin is a separate observation. -/
theorem grow_same_initial (p q : Slot → Nat) (addr page : Nat) (pre post : List LoadPages)
    (base : q .address=p .address) (file : q .offset=p .offset) (flags : q .flags=p .flags)
    (old : p .memorySize=p .fileSize) (new : q .memorySize=q .fileSize)
    (nonzero : p .fileSize≠0) (positive : q .fileSize≠0)
    (same : (q .address+q .fileSize+page-1)/page*page=(p .address+p .fileSize+page-1)/page*page) :
    initialByte (pre++loadPages page q::post) addr = initialByte (pre++loadPages page p::post) addr := by
  simp only [initialByte,List.foldl_append,List.foldl_cons]
  simp [loadPages,old,new,nonzero,positive,flags,file,base,Span.overlaps] at *
  first | assumption | rfl | grind

theorem grow_same_origin (p q : Slot → Nat) (window : Span) (page : Nat) (pre post : List LoadPages)
    (base : q .address=p .address) (file : q .offset=p .offset) (flags : q .flags=p .flags)
    (old : p .memorySize=p .fileSize) (new : q .memorySize=q .fileSize)
    (nonzero : p .fileSize≠0) (positive : q .fileSize≠0)
    (same : (q .address+q .fileSize+page-1)/page*page=(p .address+p .fileSize+page-1)/page*page) :
    pageOrigin (pre++loadPages page q::post) window = pageOrigin (pre++loadPages page p::post) window := by
  simp only [pageOrigin,List.foldl_append,List.foldl_cons]
  simp [loadPages,old,new,nonzero,positive,flags,file,base,Span.overlaps] at *
  first | assumption | rfl | grind

theorem copy_observed (src payload : ByteArray) (pos i : Nat) (fits : pos+payload.size ≤ src.size)
    (ok : i < pos ∨ pos+payload.size ≤ i ∨ src[i]? = payload[i-pos]?) :
    (payload.copySlice 0 src pos payload.size)[i]? = src[i]? := by
  have copy : payload.copySlice 0 src pos payload.size = StoredNeeded.oneCopy src pos payload := by
    simp [StoredNeeded.oneCopy,Nat.min_eq_left (show payload.size ≤ src.size-pos by omega)]
  rw [copy]
  by_cases h : i < src.size
  · rw [getElem?_pos _ i (by simpa only [StoredNeeded.one_size] using h),getElem?_pos src i h,
      StoredNeeded.one_at h]
    split
    next inside =>
      by_cases edge : pos+payload.size ≤ i
      · simp [getElem?_neg payload (i-pos) (by omega)]
      · have agree : src[i]? = payload[i-pos]? := ok.resolve_left (by omega) |>.resolve_left edge
        rw [←agree,getElem?_pos src i h]
        rfl
    next => rfl
  · rw [getElem?_neg _ i (by simpa only [StoredNeeded.one_size] using h),getElem?_neg src i h]

theorem read_frame (word : InitialWord) (src dst : ByteArray)
    (frame : ∀ i, some i ∈ word → dst[i]? = src[i]?) : word.read dst = word.read src := by
  unfold InitialWord.read
  rw [← Array.foldr_toList,← Array.foldr_toList]
  have loop (xs : List (Option Nat)) (ok : ∀ x ∈ xs, x ∈ word) :
      xs.foldr (fun off high => high*256 + ((off.bind (dst[·]?)).getD 0).toNat) 0 =
      xs.foldr (fun off high => high*256 + ((off.bind (src[·]?)).getD 0).toNat) 0 := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      rw [List.foldr_cons,List.foldr_cons,ih (fun x hx => ok x (by simp [hx]))]
      cases a with
      | none => rfl
      | some i => simp [frame i (ok _ (by simp))]
  exact loop word.toList (by simp)

theorem chosen_preserves_word (src payload : ByteArray) (origins : Array Nat)
    (first limit align pos : Nat) (word : InitialWord)
    (selected : vacantPoolStart src payload origins first limit align = some pos)
    (observed : ∀ i, some i ∈ word → i ∈ origins) :
    word.read (payload.copySlice 0 src pos payload.size) = word.read src := by
  unfold vacantPoolStart at selected
  rw [← Std.Iter.find?_toList] at selected
  have license := List.find?_some selected
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at license
  apply read_frame
  intro i hi
  apply copy_observed _ _ _ _ license.1.1.1
  have elem := observed i hi
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp elem
  have compat := Array.all_eq_true.mp license.2 j hj
  simpa only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,or_assoc] using compat

end Patchelf.Elf.ClassView
