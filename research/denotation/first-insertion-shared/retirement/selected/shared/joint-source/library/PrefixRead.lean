import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private require from Editor.Dynamic
open private scan_frame cell_left cell_right from Editor.DynamicPrefixProof
namespace PrefixRead

private theorem one (f : Format) (row : WordRow) (b : ByteArray) (old : List WordRow)
    (live : row.1 ≠ 0) (tag : row.1 < 256^f.width) (value : row.2 < 256^f.width)
    (read : wordsIn f b = .ok old) :
    wordsIn f ((f.encode row.1 f.width ++ f.encode row.2 f.width) ++ b) = .ok (row::old) := by
  let stride := 2*f.width
  let first := f.encode row.1 f.width ++ f.encode row.2 f.width
  have size : first.size = 1*stride := by simp [first,stride,encode_size,Nat.two_mul]
  have aligned : b.size % stride = 0 := by
    by_cases h : b.size % stride = 0
    · exact h
    · change b.size % (2*f.width) ≠ 0 at h
      simp [wordsIn,require,h,bind,Except.bind,throw] at read
  let n := b.size / stride
  have extent : b.size = n*stride := by
    simpa [aligned,n,Nat.mul_comm] using (Nat.mod_add_div b.size stride).symm
  have actual : cellAt f first 0 = .ok row := by
    simp [first,wire_pair,Nat.mod_eq_of_lt tag,Nat.mod_eq_of_lt value]
  rw [words_of_scan _ _ n extent] at read
  change wordsIn f (first++b) = _
  rw [words_of_scan _ _ (n+1) (by simp [size,extent,Nat.add_mul,Nat.add_comm] : (first++b).size = (n+1)*stride),
    scanWords,cell_left f first b 0 (by simp [size,stride]), actual]
  simp only [bind,Except.bind,beq_iff_eq,live,ite_false]
  apply (by simpa using scan_frame f b (first++b) n n 0 1 [] [row] old read (by omega) : _)
  intro k _
  simpa using cell_right f first b 1 k size
/-- The original body can contain any number of unused rows following its first NULL. -/
theorem wordsIn_prefixBytes (f : Format) (rows : List WordRow) {b : ByteArray} {old : List WordRow}
    (fits : ∀ r ∈ rows, r.1 ≠ 0 ∧ r.1 < 256^f.width ∧ r.2 < 256^f.width)
    (read : wordsIn f b = .ok old) : wordsIn f (prefixBytes f rows b) = .ok (rows ++ old) := by
  induction rows with
  | nil => simpa [prefixBytes] using read
  | cons r rs ih =>
    let bytes := f.encode r.1 f.width ++ f.encode r.2 f.width
    let step := fun (acc : ByteArray) (w : WordRow) => acc ++ f.encode w.1 f.width ++ f.encode w.2 f.width
    have fold := List.foldl_hom (bytes ++ ·) (g₁ := step) (g₂ := step) (l := rs) (init := .empty)
      (by intro acc w; simp [step,ByteArray.append_assoc])
    obtain ⟨live,tag,val⟩ := fits r (by simp)
    have kept := one f r (prefixBytes f rs b) _ live tag val (ih fun e he => fits e (by simp [he]))
    simp only [ByteArray.append_empty] at fold
    change wordsIn f (bytes ++ (rs.foldl step .empty ++ b)) = _ at kept
    simpa only [prefixBytes,List.foldl_cons,ByteArray.empty_append,List.cons_append] using
      ((by simpa only [←ByteArray.append_assoc,←fold] using kept) :
        wordsIn f (rs.foldl step bytes ++ b) = .ok (r :: (rs ++ old)))
end PrefixRead
