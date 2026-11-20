import Patchelf.Elf.SharedProgramSchema
open Patchelf.Elf
namespace Patchelf.Elf.ClassView.SharedCodec
private theorem bytes_get (a : Array UInt8) (i : Nat) : (⟨a⟩ : ByteArray)[i]? = a[i]? := rfl
private theorem mask (n : Nat) : n &&& 255 = n % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 8

theorem read_u64 (v : UInt64) :
    ClassView.Format.read ⟨true,false⟩ (Writer.writeU64 v) 0 8 = v.toNat := by
  simp [ClassView.Format.read, ClassView.Format.digit, Writer.writeU64]
  simp [List.range', List.foldl, bytes_get]
  simp only [mask, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  have range := v.toNat_lt_size
  simp only [Nat.reducePow, UInt64.size] at *
  omega

theorem read_u32 (v : UInt32) :
    ClassView.Format.read ⟨true,false⟩ (Writer.writeU32 v) 0 4 = v.toNat := by
  simp [ClassView.Format.read, ClassView.Format.digit, Writer.writeU32]
  simp [List.range', List.foldl, bytes_get]
  simp only [mask, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  have range := v.toNat_lt_size
  simp only [Nat.reducePow, UInt32.size] at *
  omega

 theorem scalar_read (f : Format) (n : Nat) (width : n=4 ∨ n=8) (value : Nat) :
    f.read (f.programScalar n value) 0 n = value % 256^n := by
  rcases width with rfl | rfl
  · rcases f with ⟨wide,msb⟩; cases msb
    · simpa [Format.programScalar,Format.read,Format.digit] using read_u32 value.toUInt32
    · have same : (Format.mk wide true).read
          (Format.programScalar ⟨wide,true⟩ 4 value) 0 4 =
          (Format.mk true false).read (Writer.writeU32 value.toUInt32) 0 4 := by
        simp [Format.programScalar,Format.read,Format.digit,Writer.writeU32,List.range',List.foldl,bytes_get]
      rw [same,read_u32]; simp
  · rcases f with ⟨wide,msb⟩; cases msb
    · simpa [Format.programScalar,Format.read,Format.digit] using read_u64 value.toUInt64
    · have same : (Format.mk wide true).read
          (Format.programScalar ⟨wide,true⟩ 8 value) 0 8 =
          (Format.mk true false).read (Writer.writeU64 value.toUInt64) 0 8 := by
        simp [Format.programScalar,Format.read,Format.digit,Writer.writeU64,List.range',List.foldl,bytes_get]
      rw [same,read_u64]; simp
#print axioms scalar_read


 theorem read_congr (f : Format) (a b : ByteArray) (oa ob n : Nat)
    (same : ∀ i < n, a[oa+i]? = b[ob+i]?) : f.read a oa n = f.read b ob n := by
  let step := fun (bs : ByteArray) off (v i : Nat) =>
    v*256+(bs[off+f.digit n (n-1-i)]?.getD 0).toNat
  have folds : ∀ xs : List Nat, (∀ i ∈ xs, i < n) → ∀ v,
      xs.foldl (step a oa) v = xs.foldl (step b ob) v := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons i xs ih =>
      intro bound v
      have digit : f.digit n (n-1-i) < n := by
        have hi := bound i (by simp)
        unfold Format.digit; split <;> omega
      simp only [List.foldl_cons,step,same _ digit]
      exact ih (fun j hj => bound j (by simp [hj])) _
  simpa [Format.read,step] using folds (List.range' 0 n) (by
    intro i hi; obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hi; omega) 0

 theorem scalar_size (f : Format) (n v : Nat) (width : n=4 ∨ n=8) :
    (f.programScalar n v).size = n := by
  rcases width with rfl | rfl
  · simp only [Format.programScalar,show (4 == 4) = true from rfl,if_true]
    split
    · change (Writer.writeU32 v.toUInt32).data.reverse.size = 4
      rw [Array.size_reverse]; rfl
    · rfl
  · simp only [Format.programScalar,show (8 == 4) = false from rfl,Bool.false_eq_true,if_false]
    split
    · change (Writer.writeU64 v.toUInt64).data.reverse.size = 8
      rw [Array.size_reverse]; rfl
    · rfl
 theorem read_window (f : Format) (a b c : ByteArray) :
    f.read (a++b++c) a.size b.size = f.read b 0 b.size := by
  apply read_congr
  intro i hi
  change (a++b++c).data[a.size+i]? = b.data[0+i]?
  rw [ByteArray.data_append,ByteArray.data_append]
  rw [Array.getElem?_append_left (by simp; omega)]
  rw [Array.getElem?_append_right (by simp)]
  simp
#print axioms read_window
end Patchelf.Elf.ClassView.SharedCodec
