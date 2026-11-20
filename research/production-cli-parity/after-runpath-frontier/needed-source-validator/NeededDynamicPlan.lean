import Patchelf.Elf.StoredNeeded
import TypedDynamic

namespace Patchelf.Research.StoredRows
open Elf Elf.ClassView Elf.StoredNeeded

/-- Resolve a scalar in the original write list, independently of an emitted file. -/
private def proposed (ws : Words) (pos : Nat) : Option ByteArray :=
  ws.findSome? fun (s,b) => if s.pos = pos ∧ s.len = 8 then some b else none

private def fields (ws : Words) (pos : Nat) : List Span :=
  ⟨pos,8⟩ :: (if (proposed ws (pos+8)).isSome then [] else [⟨pos+8,8⟩])

private def row (src : ByteArray) (ws : Words) (pos : Nat) : DynEntry :=
  let e := Decode.decodeDynEntry src pos
  match proposed ws (pos+8) with
  | none => e
  | some b => { e with value := Reader.readU64 b 0 }

private theorem slice64 (raw : ByteArray) (pos : Nat) (fit : pos+8 ≤ raw.size) :
    Reader.readU64 raw pos = Reader.readU64 ((⟨pos,8⟩ : Span).bytes raw) 0 := by
  simpa only [Nat.add_zero,Span.bytes] using readU64_extract_eq raw pos 8 0 (by decide) fit

private theorem decoded_word (src : ByteArray) (ws : Words) (pos : Nat) (fit : pos+16 ≤ src.size)
    (license : Licensed src ws (fields ws pos)) :
    Decode.decodeDynEntry (emit src ws) pos = row src ws pos := by
  have unchanged (p : Nat) (h : (⟨p,8⟩ : Span) ∈ fields ws pos) (fits : p+8 ≤ src.size) :
      Reader.readU64 (emit src ws) p = Reader.readU64 src p := by
    rw [slice64 _ p (by simpa using fits),slice64 src p fits,emit_read license h]
  have tag := unchanged pos (by simp [fields]) (by omega)
  cases eq : proposed ws (pos+8) with
  | none =>
    have val := unchanged (pos+8) (by simp [fields,eq]) (by omega)
    simp [row,eq,Decode.decodeDynEntry,tag,val]
  | some b =>
    obtain ⟨⟨s,b'⟩,hw,hb⟩ := List.exists_of_findSome?_eq_some eq
    dsimp only at hb
    split at hb
    next pair =>
      obtain ⟨hpos,hlen⟩ := pair
      have span : s = (⟨pos+8,8⟩ : Span) := by cases s; simp_all
      subst s
      cases hb
      have val := emit_word license hw
      have value : Reader.readU64 (emit src ws) (pos+8) = Reader.readU64 b 0 := by
        rw [slice64 _ _ (by rw [emit_size]; omega),val]
      simp [row,eq,Decode.decodeDynEntry,tag,value]
    next => contradiction

private def selected (src : ByteArray) (ws : Words) (base n : Nat) :=
  (List.range n).map fun j => row src ws (base+j*Layout.dynEntrySize)

/-- Only the source decoder, candidate words, original bytes and named pool size occur here. -/
def RowPlan (src : ByteArray) (ws : Words) (base cap limit : Nat) : Prop :=
  let old := Decode.decodeDynamic src base cap
  let n := old.size-1
  let pre := selected src ws base n
  let stop := row src ws (base+n*Layout.dynEntrySize)
  let rows := (pre++[stop]).toArray
  n+1 ≤ cap ∧ base+(n+1)*16 ≤ src.size ∧
    (∀ j : Fin (n+1), Licensed src ws (fields ws (base+j*16))) ∧
    stop.tag = .null ∧ (∀ e ∈ pre, e.tag ≠ .null) ∧
    rows.map (·.tag) = old.map (·.tag) ∧
    ∀ e ∈ rows, e.isStringRef = true → e.value.toNat < limit

instance : Decidable (RowPlan src ws base cap limit) := by unfold RowPlan; infer_instance

theorem realize (g : RowPlan src ws base cap limit) : ∃ b,
    Decode.decodeDynamic (emit src ws) base cap = b ∧
    b.map (·.tag) = (Decode.decodeDynamic src base cap).map (·.tag) ∧
    ∀ e ∈ b, e.isStringRef = true → e.value.toNat < limit := by
  let n := (Decode.decodeDynamic src base cap).size-1
  let pre := selected src ws base n
  let stop := row src ws (base+n*Layout.dynEntrySize)
  obtain ⟨room,fit,perm,stopped,live,tags,refs⟩ := g
  refine ⟨(pre++[stop]).toArray,?_,tags,refs⟩
  have length : pre.length = n := by simp [pre,selected,Layout.dynEntrySize]
  apply TypedDynamic.decode_rows _ _ _ pre stop stopped live (by simpa only [length] using room)
  intro j hj
  have bound : j < n+1 := by simpa only [length] using hj
  have ofs : base+j*16+16 ≤ src.size := by dsimp [n] at bound; omega
  change Decode.decodeDynEntry (emit src ws) (base+j*16) = _
  rw [decoded_word src ws _ ofs (perm ⟨j,bound⟩)]
  by_cases early : j < n
  · rw [List.getElem_append_left (by omega)]
    simp [pre,selected,Layout.dynEntrySize]
  · obtain rfl : j=n := by omega
    rw [List.getElem_append_right (by omega)]
    simp [length,stop,Layout.dynEntrySize]

end Patchelf.Research.StoredRows
