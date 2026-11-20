module
public import Patchelf.Elf.ClassDynamicRows
import all Std.Data.ByteSlice
@[expose] public section
open Patchelf.Elf Patchelf.Elf.ClassView

namespace Patchelf.CLI.ForeignCompound

private theorem sliceSize (raw : ByteArray) : raw.toByteSlice.size = raw.size := by
  simp [ByteArray.toByteSlice,ByteSlice.size,ByteSlice.stop,ByteSlice.start]

private theorem sliced (raw : ByteArray) (lo hi : Nat) (h : lo ≤ hi) (bound : lo ≤ raw.size) :
    (raw.toByteSlice lo hi).toByteArray = raw.extract lo (min hi raw.size) := by
  by_cases c : hi ≤ raw.size <;> simp [ByteArray.toByteSlice,h,bound,c,ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,
    ByteSlice.stop,ByteSlice.byteArray, Nat.min_def]

private theorem ofSliceBEq (a b : ByteSlice) (h : (a == b) = true) : a.toByteArray = b.toByteArray :=
  ByteArray.ext (eq_of_beq (show (a.toByteArray.data == b.toByteArray.data) = true from h))

private theorem pushed (raw : ByteArray) : (raw.push 0).extract 0 (raw.size+1) = raw.push 0 := by
  have len : raw.size+1 = (raw.push 0).size := ByteArray.size_push.symm
  rw [len]
  exact ByteArray.extract_zero_size

/-- Finding an embedded-NUL operand licenses its whole body and the first-NUL reader. -/
theorem countedSelected (pool : StringTable) (raw : ByteArray) (n : Nat)
    (internal : (StringTable.findNullFrom raw 0 0).isSome)
    (found : storedRowOffset pool raw 1 = some n) :
    pool.bytes.extract n (n+raw.size+1) = raw.push 0 ∧
    pool.lookup n = some ((StringTable.findNullFrom raw 0 0).getD raw) := by
  simp only [storedRowOffset,beq_self_eq_true,internal,Bool.and_self,ite_true] at found
  rw [← Std.Iter.find?_toList] at found
  have e := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  simp only [Std.Rco.toList_iter, ← List.range_eq_toList_rco,List.mem_range] at mem
  have rawEq := ofSliceBEq (pool.bytes.toByteSlice n (n+(raw.push 0).toByteSlice.size)) (raw.push 0).toByteSlice e
  rw [sliceSize,sliced _ _ _ (by omega) (by omega), sliced _ _ _ (by omega) (by omega)] at rawEq
  simp only [Nat.min_self,ByteArray.size_push] at rawEq
  rw [pushed] at rawEq
  have width := congrArg ByteArray.size rawEq
  simp only [ByteArray.size_extract,ByteArray.size_push] at width
  have room : n + (raw.size + 1) ≤ pool.bytes.size := by omega
  rw [Nat.min_eq_left room] at rawEq
  have whole : pool.bytes.extract n (n+raw.size+1) = raw.push 0 := by simpa [Nat.add_assoc] using rawEq
  exact ⟨whole, StringTable.lookup_of_stored_bytes _ _ _ whole⟩

/-- The existing counted window on the source supplies an occurrence to the
    exact executable selector, including an earlier equal duplicate. -/
theorem countedPresent (pool : StringTable) (raw : ByteArray) (n : Nat)
    (internal : (StringTable.findNullFrom raw 0 0).isSome)
    (whole : pool.bytes.extract n (n+raw.size+1) = raw.push 0) :
    ∃ i, storedRowOffset pool raw 1 = some i ∧ pool.bytes.extract i (i+raw.size+1) = raw.push 0 := by
  have width := congrArg ByteArray.size whole
  simp only [ByteArray.size_extract,ByteArray.size_push] at width
  have fit : n + (raw.size+1) ≤ pool.bytes.size := by omega
  have rawEq : (pool.bytes.toByteSlice n (n+(raw.push 0).toByteSlice.size)).toByteArray =
      (raw.push 0).toByteSlice.toByteArray := by
    rw [sliceSize,sliced _ _ _ (by omega) (by omega),sliced _ _ _ (by omega) (by omega)]
    simpa only [Nat.min_self,ByteArray.size_push,Nat.min_eq_left fit,pushed,Nat.add_assoc] using whole
  have cmp : (pool.bytes.toByteSlice n (n+(raw.push 0).toByteSlice.size) == (raw.push 0).toByteSlice) = true := by
    change (_ : ByteSlice).toByteArray.data == (_ : ByteSlice).toByteArray.data
    rw [rawEq]; simp
  have present : (storedRowOffset pool raw 1).isSome := by
    simp only [storedRowOffset,beq_self_eq_true,internal,Bool.and_self,ite_true,← Std.Iter.find?_toList,
      Std.Rco.toList_iter,← List.range_eq_toList_rco, List.find?_isSome,List.mem_range]
    exact ⟨n,by omega,cmp⟩
  cases result : storedRowOffset pool raw 1 with
  | none => simp [result] at present
  | some i => exact ⟨i,rfl,(countedSelected pool raw i internal result).1⟩

end Patchelf.CLI.ForeignCompound
