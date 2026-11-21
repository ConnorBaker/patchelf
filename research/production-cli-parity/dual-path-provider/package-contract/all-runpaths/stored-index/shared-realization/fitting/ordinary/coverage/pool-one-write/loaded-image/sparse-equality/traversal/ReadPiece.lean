import Algebra
namespace ObjectBlocks

def part (src : ByteArray) (off first stop k : Nat) : ByteArray :=
  src.extract (off + (max first (k*4096)-first)) (off + (min stop (k*4096+4096)-first))

def one (src : ByteArray) (off first stop k i : Nat) (old : UInt8) : UInt8 :=
  let bytes := part src off first stop k
  let pos := max first (k*4096) - k*4096
  if bytes.data.all (· == 0) then old else
  if i/4096 == k && pos ≤ i%4096 && i%4096 < pos+bytes.size then bytes[i%4096-pos]?.getD 0 else old

private theorem hit {src : ByteArray} {off first stop k i : Nat}
    (h : (i/4096 == k && max first (k*4096)-k*4096 ≤ i%4096 &&
      i%4096 < max first (k*4096)-k*4096+(part src off first stop k).size) = true) :
    first ≤ i ∧ i < stop ∧
    (part src off first stop k)[i%4096-(max first (k*4096)-k*4096)]? = src[off+(i-first)]? := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ⟨⟨key,low⟩,high⟩
  let j := i%4096-(max first (k*4096)-k*4096)
  have hj : j < (part src off first stop k).size := by dsimp [j]; omega
  have sum : i/4096*4096+i%4096 = i := by omega
  have high' := high
  rw [part,ByteArray.size_extract] at high'
  refine ⟨by omega,by omega,?_⟩
  rw [getElem?_pos (part src off first stop k) _ hj]
  have read := ByteArray.getElem_extract (b := src) (i := j) hj
  simp only [part] at *
  have index : off+(max first (k*4096)-first)+j=off+(i-first) := by dsimp [j]; omega
  have inFile := ByteArray.getElem_extract_aux hj
  rw [index] at inFile
  rw [getElem?_pos src _ inFile]
  congr 1
  exact read.trans (by simp only [index])

theorem one_outputs (src : ByteArray) (off first stop k i : Nat) (old : UInt8)
    :
    one src off first stop k i old = old ∨ first ≤ i ∧ i < stop ∧
      one src off first stop k i old = src[off+(i-first)]?.getD 0 := by
  dsimp only [one]
  split <;> first | exact .inl rfl | skip
  split
  · rename_i condition
    obtain ⟨l,r,read⟩ := hit condition
    exact .inr ⟨l,r,congrArg (·.getD 0) read⟩
  · exact .inl rfl

theorem one_forces (src : ByteArray) (off first stop i : Nat) (old : UInt8)
    (lo : first ≤ i) (hi : i < stop) (nonzero : src[off+(i-first)]?.getD 0 ≠ 0) :
    one src off first stop (i/4096) i old = src[off+(i-first)]?.getD 0 := by
  have inside : off+(i-first) < src.size := by
    apply Decidable.byContradiction
    intro above
    simp [getElem?_neg src (off+(i-first)) above] at nonzero
  let k := i/4096
  let pos := max first (k*4096)-k*4096
  have key : i/4096 = k := rfl
  have h : (i/4096 == k && pos ≤ i%4096 && i%4096 < pos+(part src off first stop k).size) = true := by
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    dsimp [part,pos,k]
    rw [ByteArray.size_extract]
    omega
  have read := (hit h).2.2
  have j : i%4096-pos < (part src off first stop k).size := by
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    omega
  have nz : ¬(part src off first stop k).data.all (· == 0) = true := by
    intro all
    have zero := Array.all_eq_true.mp all (i%4096-pos) j
    apply nonzero
    rw [←read,getElem?_pos (part src off first stop k) (i%4096-pos) j]
    exact beq_iff_eq.mp zero
  change one src off first stop k i old = _
  dsimp only [one]
  rw [if_neg nz, if_pos h, read]

end ObjectBlocks
