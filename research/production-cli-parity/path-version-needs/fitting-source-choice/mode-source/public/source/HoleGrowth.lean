import HasData
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.TrailerFrame
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

set_option linter.unusedSimpArgs false in
theorem restore_one (body : input.body = src)
    (parsed : parse out = .ok target)
    (bounded : (FileTrailer.ownership out target.elf).stop ≤ out.size)
    (holes : input.holes.filter (FileTrailer.hasData src) = #[r])
    (free : (FileTrailer.ownership out target.elf).ranges.any
      (fun span => r.start < span.stop && span.start < r.stop) = false)
    (ordered : r.start ≤ r.stop) (fit : r.stop ≤ out.size) (inhabited : FileTrailer.hasData out r = true) :
    FileTrailer.restore src original input out = .ok
      (if src.extract r.start r.stop == out.extract r.start r.stop then out
       else out ++ src.extract r.start r.stop) := by
  by_cases equal : out = src
  · subst out
    simp [FileTrailer.restore,body,pure,Except.pure]
  · have different : (out == src) = false := by simp [equal]
    unfold FileTrailer.restore
    simp only [body,different,↓reduceIte,bind,pure,Except.bind,Except.pure,holes,
      show (#[r] : Array FileTrailer.Interval).isEmpty = false from rfl,
      Bool.false_and,Bool.false_eq_true,parsed,Except.mapError]
    simp only [show ¬ (FileTrailer.ownership out target.elf).stop > out.size from by omega,↓reduceIte]
    simp only [List.forIn_toArray,List.forIn_cons,bind,pure,Except.bind,Except.pure]
    rw [free]
    cases same : src.extract r.start r.stop == out.extract r.start r.stop <;>
      simp [fit,inhabited,same,bind,pure,Except.bind,Except.pure,
        List.forIn_toArray,List.forIn_cons,ByteArray.copySlice_eq_append,Nat.add_sub_of_le ordered]
    rw [← ByteArray.size_extract (a := src) (b := r.start) (e := r.stop),← ByteArray.size_append]
    exact ByteArray.extract_zero_size
end Patchelf.Research.TrailerFrame
