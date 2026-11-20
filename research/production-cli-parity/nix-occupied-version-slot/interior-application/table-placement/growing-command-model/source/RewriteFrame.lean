import Patchelf.Elf.PathBytes
import Init.Data.Range.Lemmas
import Init.Data.ByteArray.Lemmas

namespace Patchelf.Research.PathRange
open Elf

private theorem set_data (b : ByteArray) (i : Nat) (x : UInt8) :
    (b.set! i x).data = b.data.setIfInBounds i x := by cases b; rfl

private theorem set_size (b : ByteArray) (i : Nat) (x : UInt8) : (b.set! i x).size = b.size := by
  change (b.set! i x).data.size = b.data.size
  simp [set_data]

private theorem set_frame (pre b post : ByteArray) (i : Nat) (x : UInt8) (fit : i < b.size) :
    (pre ++ b ++ post).set! (pre.size+i) x = pre ++ b.set! i x ++ post := by
  apply ByteArray.ext
  simp only [set_data, ByteArray.data_append, Array.setIfInBounds_append,Array.size_append,ByteArray.size_data]
  simp [show pre.size + i < pre.size + b.size by omega,show ¬pre.size+i < pre.size by omega, Array.append_assoc]

private def fill (b : ByteArray) (i n : Nat) :=
  (List.range' i n).foldl (fun bytes idx => bytes.set! idx 88) b

private theorem fill_frame (pre b post : ByteArray) (i n : Nat) (fit : i+n ≤ b.size) :
    fill (pre ++ b ++ post) (pre.size+i) n = pre ++ fill b i n ++ post ∧
    (fill b i n).size = b.size := by
  induction n generalizing b i with
  | zero => simp [fill]
  | succ n ih =>
    simp only [fill,List.range'_succ,List.foldl_cons] at *
    rw [set_frame pre b post i 88 (by omega),Nat.add_assoc]
    simpa [set_size] using ih (b.set! i 88) (i+1) (by rw [set_size]; omega)

private theorem copy_frame (pre b post new : ByteArray) (fit : new.size ≤ b.size) :
    new.copySlice 0 (pre ++ b ++ post) pre.size new.size =
      pre ++ new.copySlice 0 b 0 new.size ++ post := by
  simp only [ByteArray.copySlice_eq_append,ByteArray.size_data, Nat.zero_add, Nat.sub_zero,Nat.min_self,
    ByteArray.extract_zero_size,ByteArray.extract_append,ByteArray.size_append]
  simp [Nat.add_assoc,show pre.size + new.size - (pre.size + b.size) = 0 by omega,ByteArray.append_assoc]
  have hp : pre.extract (pre.size+new.size) (pre.size+(b.size+post.size)) = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.mpr (by omega)
  have hb : b.extract new.size (b.size+post.size) = b.extract new.size b.size := by
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    apply Array.extract_eq_extract_right.mpr
    simp [ByteArray.size_data] <;> omega
  simp [hp,hb,show pre.size+(b.size+post.size)-(pre.size+b.size)=post.size by omega]

private theorem rewrite_eq (b new : ByteArray) (i n : Nat) :
    rewritePathRange b i (i+n) new =
      let r := fill b i n
      if new.size ≤ n then (new.copySlice 0 r i new.size).set! (i+new.size) 0 else r := by
  simp [rewritePathRange,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,fill]
  split <;> rfl

theorem rewrite_append (pre body post new : ByteArray) (n : Nat) (fit : n < body.size) :
    rewritePathRange (pre ++ body ++ post) pre.size (pre.size+n) new =
      pre ++ rewritePathRange body 0 n new ++ post := by
  have ⟨frame,size⟩ := fill_frame pre body post 0 n (by omega)
  simp only [Nat.add_zero] at frame
  rw [rewrite_eq,show n = 0+n by omega, rewrite_eq]
  simp only [Nat.zero_add,frame]
  split
  · rename_i shorter
    rw [copy_frame _ _ _ _ (by omega)]
    apply set_frame
    simp only [ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract,ByteArray.size_data]
    omega
  · rfl

theorem rewrite_size (b new : ByteArray) (n : Nat) (fit : n < b.size) :
    (rewritePathRange b 0 n new).size = b.size := by
  have sz := (fill_frame .empty b .empty 0 n (by omega)).2
  rw [show n = 0+n by omega,rewrite_eq]
  simp only [Nat.zero_add]
  split
  · rename_i shorter
    simp only [set_size,ByteArray.copySlice_eq_append,ByteArray.size_append,ByteArray.size_extract,
      ByteArray.size_data,sz]
    omega
  · exact sz

end Patchelf.Research.PathRange
