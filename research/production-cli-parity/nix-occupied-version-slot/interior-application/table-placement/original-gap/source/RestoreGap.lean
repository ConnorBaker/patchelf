import HoleGrowth
open Patchelf.Elf ClassView
namespace FixedOrigin
open FileTrailer
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

set_option linter.unusedSimpArgs false in
theorem filled (src body : ByteArray) (r : Interval) (ordered : r.start ≤ r.stop)
    (srcFit : r.stop ≤ src.size) (bodyFit : r.stop ≤ body.size) :
    let out := src.copySlice r.start body r.start (r.stop-r.start)
    out.size = body.size ∧ out.extract r.start r.stop = src.extract r.start r.stop := by
  have start : r.start ≤ body.size := by omega
  have im := Nat.min_eq_left (show r.stop-r.start ≤ src.size-r.start by omega)
  simp only [ByteArray.copySlice_eq_append,im,Nat.add_sub_of_le ordered]
  have a : (body.extract 0 r.start).size = r.start := by simp [ByteArray.size_extract,Nat.min_eq_left start]
  have b : (src.extract r.start r.stop).size = r.stop-r.start := by simp [ByteArray.size_extract,Nat.min_eq_left srcFit]
  have ab : (body.extract 0 r.start ++ src.extract r.start r.stop).size = r.stop := by simp [a,b]; omega
  constructor
  · simp [ByteArray.size_append,a,b,ByteArray.size_extract,Nat.min_eq_left start,Nat.min_eq_left srcFit]; omega
  · rw [ByteArray.extract_append]
    simp only [ab,Nat.sub_self]
    have tail (x : ByteArray) : x.extract (r.start-r.stop) 0 = ByteArray.empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
    rw [tail,ByteArray.append_empty]
    apply ByteArray.extract_append_eq_right a.symm
    omega

private theorem finishCopy (src out : ByteArray) :
    src.copySlice src.size out out.size 0 = out := by simp [ByteArray.copySlice_eq_append]
set_option linter.unusedSimpArgs false in
theorem restoreGap (body : input.body = src) (parsed : parse raw = .ok target)
    (bounded : (ownership raw target.elf).stop ≤ raw.size)
    (holes : input.holes.filter (hasData src) = #[r])
    (free : (ownership raw target.elf).ranges.any (fun span => r.start < span.stop && span.start < r.stop) = false)
    (ordered : r.start ≤ r.stop) (fit : r.stop ≤ src.size) (within : r.stop ≤ raw.size)
    (emptyGap : hasData raw r = false) :
    ∃ out, restore src old input raw = .ok out ∧ r.stop ≤ out.size ∧
      out.extract r.start r.stop = src.extract r.start r.stop ∧
      (out = raw ∨ out = src.copySlice r.start raw r.start (r.stop-r.start)) := by
  by_cases eq : raw = src
  · subst raw
    exact ⟨src,by simp [restore,body,pure,Except.pure],fit,rfl,Or.inl rfl⟩
  have changed : (raw == src) = false := by simp [eq]
  unfold restore
  simp only [body,changed,↓reduceIte,bind,pure,Except.bind,Except.pure,holes,
    show (#[r] : Array Interval).isEmpty = false from rfl,
    Bool.false_and,Bool.false_eq_true,parsed,Except.mapError,
    show ¬ (ownership raw target.elf).stop > raw.size from by omega,↓reduceIte,
    List.forIn_toArray,List.forIn_cons,free]
  cases same : src.extract r.start r.stop == raw.extract r.start r.stop
  · refine ⟨src.copySlice r.start raw r.start (r.stop-r.start),?_,?_,?_,Or.inr rfl⟩
    · simp [within,emptyGap,same,bind,pure,Except.bind,Except.pure,List.forIn_toArray,List.forIn_cons,finishCopy]
    · rw [(filled src raw r ordered fit within).1];exact within
    · exact (filled src raw r ordered fit within).2
  · refine ⟨raw,?_,within,(beq_iff_eq.mp same).symm,Or.inl rfl⟩
    simp [within,same,bind,pure,Except.bind,Except.pure,List.forIn_toArray,List.forIn_cons,
      ByteArray.copySlice_eq_append]
end FixedOrigin
#print axioms FixedOrigin.restoreGap
