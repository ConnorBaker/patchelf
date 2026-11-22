import WordImage
open Patchelf Elf ClassView StoredNeeded
namespace NeededWord

deriving instance DecidableEq for Span

def lane (p : Nat) : Span := ⟨p,8⟩

/-- Every live operand keeps its tag bytes. A selected value receives its new
little-endian word and every other value retains its source bytes. -/

def right (src : ByteArray) (ws : Words) (x y : UInt64) (p : Nat) : Prop :=
  let d := Decode.decodeDynEntry src p
  Licensed src ws [lane p] ∧
    if d.tag = .needed ∧ d.value = x then ws.any (fun w => decide (w = (lane (p+8),Writer.writeU64 y))) = true
    else Licensed src ws [lane (p+8)]

instance : Decidable (right src ws x y p) := by unfold right; dsimp only; split <;> infer_instance

private theorem keptWord (ok : Licensed src ws [lane p]) :
    Reader.readU64 (emit src ws) p = Reader.readU64 src p := by
  have sz := (ok.2 (lane p) (by simp)).1
  change p+8≤src.size at sz
  have read := emit_read ok (s:=lane p) (by simp)
  simpa only [Nat.add_zero] using
    (readU64_extract_eq (emit src ws) p 8 0 (by decide) (by simpa using sz)).trans
      ((congrArg (Reader.readU64 · 0) read).trans (readU64_extract_eq src p 8 0 (by decide) sz).symm)

private theorem placedWord (ok : Licensed src ws []) (w : (lane p,Writer.writeU64 y) ∈ ws) :
    Reader.readU64 (emit src ws) p = y := by
  have sz := (ok.1 _ w).1
  change p+8≤src.size at sz
  have got := emit_word ok w
  simpa only [Nat.add_zero] using
    (readU64_extract_eq (emit src ws) p 8 0 (by decide) (by simpa using sz)).trans
      ((congrArg (Reader.readU64 · 0) got).trans (readU64_writeU64 y))

theorem row_eq (ok : Licensed src ws []) (lanes : right src ws x y p) :
    Decode.decodeDynEntry (emit src ws) p = replace x y (Decode.decodeDynEntry src p) := by
  obtain ⟨tag,value⟩ := lanes
  unfold replace
  split <;> rename_i selected
  · rw [if_pos selected] at value
    obtain ⟨w,mem,eq⟩ := List.any_eq_true.mp value
    rw [decide_eq_true_eq] at eq
    subst w
    simp only [Decode.decodeDynEntry,Nat.add_zero,keptWord tag,placedWord ok mem]
  · rw [if_neg selected] at value
    simp only [Decode.decodeDynEntry,Nat.add_zero,keptWord tag,keptWord value]

private theorem loop_map (p count live : Nat) (last : (Decode.decodeDynEntry src (p+(live-1)*Layout.dynEntrySize)).tag=.null)
    (same : ∀ k : Fin live,
    Decode.decodeDynEntry dst (p+k*Layout.dynEntrySize)=replace x y (Decode.decodeDynEntry src (p+k*Layout.dynEntrySize)))
    (j : Nat) (acc : Array DynEntry) (inPrefix : j<live) :
    Decode.decodeDynamicLoop dst p count j (acc.map (replace x y)) =
      (Decode.decodeDynamicLoop src p count j acc).map (replace x y) := by
  let n := count-j
  have measure : count-j=n := rfl
  clear_value n
  induction n generalizing j acc with
  | zero =>
    have stop : j≥count := by omega
    rw [Decode.decodeDynamicLoop,Decode.decodeDynamicLoop,dif_pos stop,dif_pos stop]
  | succ n ih =>
    have inside : j<count := by omega
    have stop := Nat.not_le.mpr inside
    rw [Decode.decodeDynamicLoop,Decode.decodeDynamicLoop,dif_neg stop,dif_neg stop,same ⟨j,inPrefix⟩]
    dsimp only
    simp only [replace_tag,←Array.map_push]
    by_cases terminal : (Decode.decodeDynEntry src (p+j*Layout.dynEntrySize)).tag=.null
    · simp only [terminal]
    · have next : j+1<live := by
        by_cases good : j+1<live
        · exact good
        exfalso
        have atLast : j=live-1 := by omega
        exact terminal (atLast ▸ last)
      cases ht : (Decode.decodeDynEntry src (p+j*Layout.dynEntrySize)).tag with
      | null => exact (terminal ht).elim
      | _ => exact ih (j+1) _ next (by omega)

theorem mapped_section (ok : Licensed src ws []) (s : SectionHeader) (kind : s.type=Layout.ShType.SHT_DYNAMIC)
    (n : Nat) (nonempty : 0<n) (last : (Decode.decodeDynEntry src (s.offset.val+(n-1)*Layout.dynEntrySize)).tag=.null)
    (rights : ∀ k : Fin n, right src ws x y (s.offset.val+k*Layout.dynEntrySize)) :
    decodeSectionContent (emit src ws) s =
      .dynamic ((Decode.decodeDynamic src s.offset.val (s.size.val/Layout.dynEntrySize)).map (replace x y)) := by
  simp only [decodeSectionContent,kind]
  change SectionContent.dynamic _ = .dynamic _
  congr 1
  simpa only [Decode.decodeDynamic,Array.map_empty] using loop_map _ _ n last (fun k => row_eq ok (rights k)) 0 #[] nonempty
end NeededWord
