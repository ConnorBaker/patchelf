import Patchelf.CLI

namespace Patchelf.CLI

theorem appendPathComponent_regroup_iff (x y z : ByteArray) :
    appendPathComponent (appendPathComponent x y) z =
      appendPathComponent x (appendPathComponent y z) ↔
        (x.isEmpty || !y.isEmpty) = true := by
  by_cases hx : x.isEmpty
  · simp [appendPathComponent,hx]
  · have full : (x.push 58 ++ y).isEmpty = false := by
      simp [ByteArray.isEmpty,ByteArray.size_append,ByteArray.size_push]
    by_cases hy : y.isEmpty
    · simp only [appendPathComponent,hx,hy,full,Bool.not_true,Bool.false_or,
        Bool.false_eq_true,iff_false,if_false,if_true]
      intro eq
      have lengths := congrArg ByteArray.size eq
      simp only [ByteArray.size_push,ByteArray.size_append] at lengths
      omega
    · simp [appendPathComponent,hx,hy,full,ByteArray.ext_iff,Array.append_assoc]

theorem appendPathComponent_fold_append (initial : ByteArray) (first second : List ByteArray) :
    (first ++ second).foldl appendPathComponent initial =
      second.foldl appendPathComponent (first.foldl appendPathComponent initial) :=
  List.foldl_append

end Patchelf.CLI
