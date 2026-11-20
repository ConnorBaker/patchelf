import ErasePhases
import ProjectedNotes
namespace Patchelf.Elf.ResolutionCache.Phases
open Encoder Reader StoredNeeded ClassView

def push (size : Nat) (ws : Words) (pos : Nat) (b : ByteArray) : Words :=
  if pos+b.size ≤ size then (⟨pos,b.size⟩,b)::ws else ws

theorem emit_push (src : ByteArray) (ws : Words) (pos : Nat) (b : ByteArray) :
  emit src (push src.size ws pos b) = splice (emit src ws) pos b := by
  unfold push
  split
  next h =>
    change oneCopy (emit src ws) pos b = _
    simp [oneCopy,ByteArray.copySlice_eq_append,splice,h,Nat.min_eq_left (show b.size ≤ src.size-pos by omega)]
  next h => simp [splice,h]

def readByte (src : ByteArray) (ws : Words) (pos : Nat) :=
  if pos < src.size then (assigned ws pos).getD (readU8 src pos) else 0

theorem byte_push (src : ByteArray) (ws : Words) (pos : Nat) (b : ByteArray) (i : Nat) :
    readByte src (push src.size ws pos b) i =
      (if pos+b.size ≤ src.size ∧ pos ≤ i ∧ i < pos+b.size then readU8 b (i-pos) else readByte src ws i) := by
  by_cases fit : pos+b.size ≤ src.size
  · simp only [push,fit,↓reduceIte,true_and]
    by_cases inside : pos ≤ i ∧ i < pos+b.size
    · obtain ⟨lo,hi⟩ := inside
      have ins : i < src.size := by omega
      have bb : i-pos < b.size := by omega
      simp [readByte,assigned,lo,hi,ins,bb,readU8]
    · simp only [inside, ↓reduceIte]
      by_cases lo : pos ≤ i
      · have far : b.size ≤ i-pos := by omega
        simp [readByte,assigned,lo,getElem?_neg b (i-pos) (by omega : ¬ i-pos < b.size)]
      · simp [readByte,assigned,lo]
  · simp [push,fit]

theorem read_byte (src : ByteArray) (ws : Words) (valid : ∀ w ∈ ws, w.1.pos+w.2.size ≤ src.size ∧ w.1.len=w.2.size) (i : Nat) :
    readU8 (emit src ws) i = readByte src ws i := by
  induction ws with
  | nil => by_cases h : i < src.size <;> simp [emit,readByte,assigned,readU8,h]
  | cons w ws ih =>
    obtain ⟨s,b⟩ := w
    obtain ⟨fit,len⟩ := valid (s,b) (by simp)
    dsimp only at fit len
    have eq : (s,b)::ws = push src.size ws s.pos b := by
      cases s; simp_all [push]
    rw [eq,emit_push,byte_push]
    by_cases hi : i < src.size
    · by_cases inside : s.pos ≤ i ∧ i < s.pos+b.size
      · simp only [fit,inside,true_and,↓reduceIte]
        exact readU8_splice_at_off_inside _ _ _ (by simpa only [emit_size]) _ inside.1 inside.2
      · simp only [fit,inside,true_and,↓reduceIte]
        rw [readU8_splice_disjoint _ _ _ (by simpa only [emit_size]) _ (by simpa only [emit_size]) (by omega)]
        exact ih fun y hy => valid y (by simp [hy])
    · have no : ¬(s.pos ≤ i ∧ i < s.pos+b.size) := by omega
      simp [fit,no,readU8,hi,readByte]

end Patchelf.Elf.ResolutionCache.Phases
