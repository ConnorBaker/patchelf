import Editor.NamedDynamic
import Init.Data.Range.Lemmas
open Editor Header Dynamic
namespace Editor.Dynamic
/-- The ordinary dynamic-cell reader decodes both ordinary encodings, modulo the file width. -/
theorem wire_pair (f : Format) (a b : Nat) :
    Named.cellAt f (f.encode a f.width ++ f.encode b f.width) 0 =
      .ok (a%256^f.width,b%256^f.width) := by
  have size : (f.encode a f.width ++ f.encode b f.width).size = 2*f.width := by simp [encode_size]; omega
  simp only [Named.cellAt,Nat.zero_mul,Nat.zero_add,Nat.one_mul,←size,ByteArray.extract_zero_size]
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;>
    simp [Format.width,Format.pick,Format.read,word,encode_size,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals simp (disch := decide) [List.range'_succ,List.foldl,pure,Except.pure]
  all_goals simp (disch := simp only [ByteArray.size_append,encode_size,Format.width,Format.pick]; decide) only
    [getElem!_pos,ByteArray.getElem_eq_getElem_data]
  all_goals simp [Format.encode,le,Array.getElem_reverse,
    Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat'] <;> omega

private theorem prefix_cons (f : Format) (r : WordRow) (rs : List WordRow) (tail : ByteArray) :
    prefixBytes f (r::rs) tail = (f.encode r.1 f.width ++ f.encode r.2 f.width) ++ prefixBytes f rs tail := by
  let put (b : ByteArray) (p : WordRow) := b ++ f.encode p.1 f.width ++ f.encode p.2 f.width
  have h := List.foldl_hom (put .empty r ++ ·) (g₁ := put) (g₂ := put) (init := .empty) (l := rs)
    (fun b p => by simp [put,ByteArray.append_assoc])
  simpa [prefixBytes,put,ByteArray.append_assoc] using congrArg (· ++ tail) h

theorem prefix_cell (f : Format) (rs : List WordRow) (tail : ByteArray) (i : Nat) (h : i < rs.length) :
    Named.cellAt f (prefixBytes f rs tail) i = .ok (rs[i].1 % 256^f.width, rs[i].2 % 256^f.width) := by
  induction rs generalizing i with
  | nil => simp at h
  | cons r rs ih =>
    rw [prefix_cons]
    let head := f.encode r.1 f.width ++ f.encode r.2 f.width
    have width : head.size = 2*f.width := by simp [head,encode_size,Nat.two_mul]
    cases i with
    | zero => rw [Named.cell_left f head _ 0 (by simp [width])]; exact wire_pair f r.1 r.2
    | succ i =>
      simpa [Nat.add_comm 1 i] using (Named.cell_right f head _ 1 i (by simpa using width)).trans (ih i (by simpa using h))

private theorem word_bounded (b : ByteArray) (pos width : Nat) (big : Bool)
    {v : Nat} (h : word b pos width big = .ok v) : v < 256^width := by
  have radix (digit : Nat → UInt8) (n : Nat) :
      (List.range' 0 n).foldl (fun v i => v*256+(digit i).toNat) 0 < 256^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have bound := (digit n).toNat_lt
      simp [List.range'_1_concat, Nat.pow_succ] <;> omega
  by_cases truncated : pos+width > b.size
  · simp [word,truncated,Except.bind,bind] at h
  · simp [word,truncated,Std.Legacy.Range.forIn_eq_forIn_range'] at h
    change Except.ok (ε := String) _ = .ok v at h
    cases h
    exact radix (fun i => b[pos+(if big then i else width-1-i)]!) _
/-- Each component of a successful dynamic-cell reading fits its declared ELF word. -/
theorem Named.cellAt_bounded {f : Format} {bytes : ByteArray} {i : Nat} {r : WordRow}
    (h : Named.cellAt f bytes i = .ok r) : r.1 < 256^f.width ∧ r.2 < 256^f.width := by
  let cell := bytes.extract (i*(2*f.width)) ((i+1)*(2*f.width))
  cases tag : f.read cell 0 f.width <;> cases value : f.read cell f.width f.width <;>
    simp only [cell] at tag value <;> simp [Named.cellAt,tag,value,bind,Except.bind,pure,Except.pure] at h
  subst r
  exact ⟨word_bounded _ _ _ _ tag, word_bounded _ _ _ _ value⟩

end Editor.Dynamic
