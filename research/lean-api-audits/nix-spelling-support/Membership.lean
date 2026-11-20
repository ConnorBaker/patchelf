import Projection
import Std.Data.HashSet.Lemmas
open Std
local instance : LawfulBEq ByteArray := Patchelf.Elf.ClassView.byteArrayLawfulBEq
theorem spelling_membership (names : List ByteArray) (p : ByteArray) :
    (HashSet.ofList names).contains p = names.contains p := by
  exact HashSet.contains_ofList
